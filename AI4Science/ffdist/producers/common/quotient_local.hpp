#ifndef CIRCUIT_DISTANCE_QUOTIENT_LOCAL_HPP
#define CIRCUIT_DISTANCE_QUOTIENT_LOCAL_HPP

// Exact same H-only slack-0/1/2 predicate as quotient_cut.hpp, with a persistent
// instance index and per-thread scratch space. No frozen v1 code is modified.
// See ../quotient_local_proof.md. Status zero means currently free.
//
// Index is immutable after construction and may be shared. Workspace must be
// private to one thread and not used recursively while evaluate is running.
// evaluate's domains must be the FULL free neighborhoods of disjoint odd
// detectors. evaluate_packing derives and verifies those neighborhoods itself.

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace packing_quotient_local {

using Word = std::uint64_t;
using Bits = std::vector<Word>;
using Support = std::vector<int>;

inline Word hash_step(Word h, Word x) {
    h ^= x;
    h *= 1099511628211ULL;
    h ^= h >> 29;
    return h;
}

struct SupportHash {
    std::size_t operator()(const Support &s) const noexcept {
        Word h = 1469598103934665603ULL;
        for (int d : s) h = hash_step(h, static_cast<Word>(d) + 1);
        return static_cast<std::size_t>(h);
    }
};

struct Index {
    int nd;
    int nc;
    std::size_t syndrome_words;
    std::size_t max_column_weight = 0;
    std::vector<Support> supports;
    std::vector<std::vector<int>> detector_columns;
    // All IDs are retained: identical detector vectors can have distinct
    // logical labels, and their current availability can differ.
    std::unordered_map<Support, std::vector<int>, SupportHash> exact_columns;

    Index(int detector_count, const std::vector<Support> &column_supports)
        : nd(detector_count), nc(0), syndrome_words(0), supports(column_supports) {
        if (nd < 0 || supports.size() > static_cast<std::size_t>(std::numeric_limits<int>::max()))
            throw std::invalid_argument("index dimensions");
        nc = static_cast<int>(supports.size());
        syndrome_words = (static_cast<std::size_t>(nd) + 63) / 64;
        detector_columns.resize(nd);
        exact_columns.reserve(supports.size());
        for (int c = 0; c < nc; ++c) {
            auto &s = supports[c];
            std::sort(s.begin(), s.end());
            for (std::size_t j = 0; j < s.size(); ++j) {
                if (s[j] < 0 || s[j] >= nd || (j != 0 && s[j] == s[j - 1]))
                    throw std::invalid_argument("invalid column support");
                detector_columns[s[j]].push_back(c);
            }
            max_column_weight = std::max(max_column_weight, s.size());
            exact_columns[s].push_back(c);
        }
    }
};

struct Result {
    bool cut = false;
    bool evaluated = false;
    int packing = 0;
    int slack = 0;
    std::size_t span_rank = 0;
    std::size_t domain_columns = 0;
    std::size_t outside_examined = 0;  // local outside columns actually projected
    std::size_t local_rows = 0;
    std::size_t quotient_bits = 0;
    std::size_t local_candidates = 0;
    std::size_t far_queries = 0;
    std::size_t far_ids_checked = 0;
};

inline std::size_t product_size(std::size_t a, std::size_t b) {
    if (b != 0 && a > std::numeric_limits<std::size_t>::max() / b)
        throw std::length_error("quotient scratch overflow");
    return a * b;
}

struct Workspace {
    Word epoch = 0;
    std::vector<Word> row_epoch, domain_epoch, candidate_epoch;
    std::vector<int> row_local;
    std::vector<int> local_rows, candidates;
    std::vector<std::vector<int>> packed_domains;
    std::vector<Word> basis, temporary, local_residual, projection, residual;
    std::vector<std::uint8_t> pivot;
    std::vector<int> quotient_rows;
    std::vector<Word> labels, label_scratch, key_hashes;
    std::vector<std::size_t> slots;
    Support external_scratch;
    std::size_t local_words = 0;
    std::size_t quotient_words = 0;

    void begin(const Index &index) {
        if (row_epoch.size() != static_cast<std::size_t>(index.nd) ||
            domain_epoch.size() != static_cast<std::size_t>(index.nc)) {
            row_epoch.assign(index.nd, 0);
            row_local.resize(index.nd);
            domain_epoch.assign(index.nc, 0);
            candidate_epoch.assign(index.nc, 0);
            epoch = 0;
        }
        if (++epoch == 0) {
            std::fill(row_epoch.begin(), row_epoch.end(), 0);
            std::fill(domain_epoch.begin(), domain_epoch.end(), 0);
            std::fill(candidate_epoch.begin(), candidate_epoch.end(), 0);
            epoch = 1;
        }
        local_rows.clear();
        candidates.clear();
        quotient_rows.clear();
        external_scratch.clear();
    }

    void add_row(int d) {
        if (row_epoch[d] == epoch) return;
        row_epoch[d] = epoch;
        row_local[d] = static_cast<int>(local_rows.size());
        local_rows.push_back(d);
    }
};

inline void check_state_dimensions(const Index &index, const Bits &syndrome,
                                   const std::vector<std::uint8_t> &status) {
    if (syndrome.size() != index.syndrome_words || status.size() != static_cast<std::size_t>(index.nc))
        throw std::invalid_argument("state dimensions");
    if ((index.nd & 63) != 0 && (syndrome.back() >> (index.nd & 63)) != 0)
        throw std::invalid_argument("nonzero syndrome padding");
}

inline void toggle_support(Bits &target, const Support &support, const Workspace &ws) {
    for (int d : support) {
        const std::size_t p = static_cast<std::size_t>(ws.row_local[d]);
        target[p >> 6] ^= Word(1) << (p & 63);
    }
}

inline void insert_difference(Workspace &ws, std::size_t &rank) {
    std::size_t top = ws.local_words;
    while (top != 0) {
        while (top != 0 && ws.temporary[top - 1] == 0) --top;
        if (top == 0) return;
        const std::size_t p = 64 * (top - 1) + 63 -
            static_cast<unsigned>(__builtin_clzll(ws.temporary[top - 1]));
        Word *row = ws.basis.data() + p * ws.local_words;
        if (!ws.pivot[p]) {
            std::copy(ws.temporary.begin(), ws.temporary.begin() + top, row);
            ws.pivot[p] = 1;
            ++rank;
            return;
        }
        for (std::size_t w = 0; w < top; ++w) ws.temporary[w] ^= row[w];
    }
}

inline void reduce_local_residual(Workspace &ws) {
    for (std::size_t i = ws.local_rows.size(); i != 0; --i) {
        const std::size_t p = i - 1;
        if (!ws.pivot[p] || ((ws.local_residual[p >> 6] >> (p & 63)) & Word(1)) == 0) continue;
        const Word *row = ws.basis.data() + p * ws.local_words;
        for (std::size_t w = 0; w <= (p >> 6); ++w) ws.local_residual[w] ^= row[w];
    }
}

// Project each row-unit vector once. A basis row has its highest bit at its
// pivot, so the projected pivot unit is the sum of already-computed lower
// units. Labels use ONLY nonpivot coordinates, with arbitrary word count.
inline void build_projection(Workspace &ws) {
    for (std::size_t p = 0; p < ws.local_rows.size(); ++p)
        if (!ws.pivot[p]) ws.quotient_rows.push_back(ws.local_rows[p]);
    ws.quotient_words = (ws.quotient_rows.size() + 63) / 64;
    ws.projection.assign(product_size(ws.local_rows.size(), ws.quotient_words), 0);
    ws.residual.assign(ws.quotient_words, 0);
    std::size_t free_coordinate = 0;
    for (std::size_t p = 0; p < ws.local_rows.size(); ++p) {
        Word *out = ws.projection.data() + p * ws.quotient_words;
        if (!ws.pivot[p]) {
            out[free_coordinate >> 6] = Word(1) << (free_coordinate & 63);
            if ((ws.local_residual[p >> 6] >> (p & 63)) & Word(1))
                ws.residual[free_coordinate >> 6] |= Word(1) << (free_coordinate & 63);
            ++free_coordinate;
            continue;
        }
        const Word *row = ws.basis.data() + p * ws.local_words;
        for (std::size_t w = 0; w <= (p >> 6); ++w) {
            Word x = row[w];
            if (w == (p >> 6)) x &= ~(Word(1) << (p & 63));
            while (x != 0) {
                const unsigned bit = static_cast<unsigned>(__builtin_ctzll(x));
                x &= x - 1;
                const std::size_t q = 64 * w + bit;
                const Word *src = ws.projection.data() + q * ws.quotient_words;
                for (std::size_t k = 0; k < ws.quotient_words; ++k) out[k] ^= src[k];
            }
        }
    }
}

inline bool same_external(const Index &index, const Workspace &ws, int ca, int cb) {
    const Support &a = index.supports[ca], &b = index.supports[cb];
    std::size_t i = 0, j = 0;
    while (true) {
        while (i < a.size() && ws.row_epoch[a[i]] == ws.epoch) ++i;
        while (j < b.size() && ws.row_epoch[b[j]] == ws.epoch) ++j;
        if (i == a.size() || j == b.size()) return i == a.size() && j == b.size();
        if (a[i++] != b[j++]) return false;
    }
}

template <std::size_t FixedWords>
inline Result scan_local(const Index &index, Workspace &ws,
                         const std::vector<std::uint8_t> &status, Result result) {
    const std::size_t words = FixedWords == 0 ? ws.quotient_words : FixedWords;
    std::array<Word, FixedWords == 0 ? 1 : FixedWords> small{};
    if (FixedWords == 0) ws.label_scratch.resize(words);
    Word *label = FixedWords == 0 ? ws.label_scratch.data() : small.data();
    if (result.slack == 2) {
        ws.labels.resize(product_size(ws.candidates.size(), words));
        ws.key_hashes.resize(ws.candidates.size());
        std::size_t capacity = 1;
        const std::size_t needed = product_size(ws.candidates.size(), 2);
        while (capacity < needed) {
            if (capacity > std::numeric_limits<std::size_t>::max() / 2)
                throw std::length_error("local hash table overflow");
            capacity *= 2;
        }
        ws.slots.assign(capacity, 0);
    }
    for (std::size_t j = 0; j < ws.candidates.size(); ++j) {
        const int c = ws.candidates[j];
        std::fill(label, label + words, 0);
        Word external_hash = 1469598103934665603ULL;
        bool has_external = false;
        for (int d : index.supports[c]) {
            if (ws.row_epoch[d] != ws.epoch) {
                has_external = true;
                if (result.slack == 1) break;  // cannot be a matching singleton
                external_hash = hash_step(external_hash, static_cast<Word>(d) + 1);
            } else {
                const Word *src = ws.projection.data() + static_cast<std::size_t>(ws.row_local[d]) * words;
                for (std::size_t w = 0; w < words; ++w) label[w] ^= src[w];
            }
        }
        ++result.outside_examined;
        if (result.slack == 1 && has_external) continue;
        bool equals_residual = true;
        for (std::size_t w = 0; w < words; ++w)
            if (label[w] != ws.residual[w]) { equals_residual = false; break; }
        if (equals_residual) {
            if (!has_external) return result;  // exact outside singleton
            // A far complement must have the FULL detector support equal to
            // this column's external support. Query all IDs with that support.
            ++result.far_queries;
            ws.external_scratch.clear();
            for (int d : index.supports[c])
                if (ws.row_epoch[d] != ws.epoch) ws.external_scratch.push_back(d);
            const auto hit = index.exact_columns.find(ws.external_scratch);
            if (hit != index.exact_columns.end()) {
                for (int partner : hit->second) {
                    ++result.far_ids_checked;
                    if (partner != c && status[partner] == 0 && ws.domain_epoch[partner] != ws.epoch)
                        return result;
                }
            }
        }
        if (result.slack == 1) continue;
        Word wanted_hash = external_hash, own_hash = external_hash;
        for (std::size_t w = 0; w < words; ++w) {
            wanted_hash = hash_step(wanted_hash, label[w] ^ ws.residual[w]);
            own_hash = hash_step(own_hash, label[w]);
        }
        const std::size_t mask = ws.slots.size() - 1;
        std::size_t pos = static_cast<std::size_t>(wanted_hash) & mask;
        while (ws.slots[pos] != 0) {
            const std::size_t previous = ws.slots[pos] - 1;
            if (ws.key_hashes[previous] == wanted_hash) {
                const Word *old = ws.labels.data() + previous * words;
                bool same = true;
                for (std::size_t w = 0; w < words; ++w)
                    if (old[w] != (label[w] ^ ws.residual[w])) { same = false; break; }
                if (same && same_external(index, ws, c, ws.candidates[previous])) return result;
            }
            pos = (pos + 1) & mask;
        }
        // Store only local candidates already seen. Exact key equality is
        // checked on hits; no hash collision can change the mathematical test.
        ws.key_hashes[j] = own_hash;
        std::copy(label, label + words, ws.labels.data() + j * words);
        pos = static_cast<std::size_t>(own_hash) & mask;
        while (ws.slots[pos] != 0) pos = (pos + 1) & mask;
        ws.slots[pos] = j + 1;
    }
    result.cut = true;
    return result;
}

inline Result evaluate(const Index &index, Workspace &ws, const Bits &syndrome,
                       const std::vector<std::uint8_t> &status,
                       const std::vector<std::vector<int>> &domains, int budget) {
    check_state_dimensions(index, syndrome, status);
    if (domains.size() > static_cast<std::size_t>(std::numeric_limits<int>::max()))
        throw std::invalid_argument("too many packed domains");
    ws.begin(index);
    Result result;
    result.packing = static_cast<int>(domains.size());
    result.slack = budget < result.packing ? -1 : budget - result.packing;
    for (const auto &domain : domains) {
        if (domain.empty()) throw std::invalid_argument("empty packed domain");
        for (int c : domain) {
            if (c < 0 || c >= index.nc || status[c] != 0) throw std::invalid_argument("invalid packed column");
            if (ws.domain_epoch[c] == ws.epoch) throw std::invalid_argument("overlapping packed domains");
            ws.domain_epoch[c] = ws.epoch;
            ++result.domain_columns;
            for (int d : index.supports[c]) ws.add_row(d);
        }
    }
    if (result.slack < 0) { result.cut = result.evaluated = true; return result; }
    if (result.slack > 2) return result;
    result.evaluated = true;
    for (std::size_t w = 0; w < syndrome.size(); ++w) {
        Word x = syndrome[w];
        while (x != 0) {
            const unsigned bit = static_cast<unsigned>(__builtin_ctzll(x));
            x &= x - 1;
            ws.add_row(static_cast<int>(64 * w + bit));
        }
    }
    const std::size_t m = ws.local_rows.size();
    result.local_rows = m;
    ws.local_words = (m + 63) / 64;
    ws.basis.assign(product_size(m, ws.local_words), 0);
    ws.pivot.assign(m, 0);
    ws.local_residual.assign(ws.local_words, 0);
    ws.temporary.resize(ws.local_words);
    for (std::size_t w = 0; w < syndrome.size(); ++w) {
        Word x = syndrome[w];
        while (x != 0) {
            const unsigned bit = static_cast<unsigned>(__builtin_ctzll(x));
            x &= x - 1;
            const std::size_t p = static_cast<std::size_t>(ws.row_local[64 * w + bit]);
            ws.local_residual[p >> 6] ^= Word(1) << (p & 63);
        }
    }
    for (const auto &domain : domains) {
        const Support &base = index.supports[domain.front()];
        toggle_support(ws.local_residual, base, ws);
        for (std::size_t j = 1; j < domain.size(); ++j) {
            std::fill(ws.temporary.begin(), ws.temporary.end(), 0);
            toggle_support(ws.temporary, base, ws);
            toggle_support(ws.temporary, index.supports[domain[j]], ws);
            insert_difference(ws, result.span_rank);
        }
    }
    result.quotient_bits = m - result.span_rank;
    reduce_local_residual(ws);
    bool residual_zero = true;
    for (Word x : ws.local_residual) if (x != 0) { residual_zero = false; break; }
    if (residual_zero) return result;
    if (result.slack == 0) { result.cut = true; return result; }
    build_projection(ws);
    // Every representing singleton/pair has at least one column touching B.
    // Enumerate this union through adjacency, with no all-column scan/clear.
    for (int d : ws.local_rows) {
        for (int c : index.detector_columns[d]) {
            if (status[c] != 0 || ws.domain_epoch[c] == ws.epoch || ws.candidate_epoch[c] == ws.epoch) continue;
            ws.candidate_epoch[c] = ws.epoch;
            ws.candidates.push_back(c);
        }
    }
    result.local_candidates = ws.candidates.size();
    if (ws.quotient_words == 1) return scan_local<1>(index, ws, status, result);
    if (ws.quotient_words == 2) return scan_local<2>(index, ws, status, result);
    return scan_local<0>(index, ws, status, result);
}

// Preferred integration entry point: avoids allocating fresh domain vectors
// at each call and validates the full packed-detector premises locally.
inline Result evaluate_packing(const Index &index, Workspace &ws, const Bits &syndrome,
                               const std::vector<std::uint8_t> &status,
                               const std::vector<int> &packed_detectors, int budget) {
    check_state_dimensions(index, syndrome, status);
    ws.packed_domains.resize(packed_detectors.size());
    for (std::size_t i = 0; i < packed_detectors.size(); ++i) {
        const int d = packed_detectors[i];
        if (d < 0 || d >= index.nd || ((syndrome[d >> 6] >> (d & 63)) & Word(1)) == 0)
            throw std::invalid_argument("invalid packed detector");
        auto &domain = ws.packed_domains[i];
        domain.clear();
        for (int c : index.detector_columns[d]) if (status[c] == 0) domain.push_back(c);
    }
    return evaluate(index, ws, syndrome, status, ws.packed_domains, budget);
}

}  // namespace packing_quotient_local

#endif
