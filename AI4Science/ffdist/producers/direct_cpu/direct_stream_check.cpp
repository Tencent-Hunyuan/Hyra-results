// Independent local proof checker: no heuristic search or cached lower bound.
#include "gzip_reader.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
int rows, logs, n, cap;
vector<vector<int>> support, touches;
vector<uint64_t> labels;
vector<unsigned char> available, syndrome, seen;
uint64_t effect = 0, visited = 0;
GzipReader *proof;
void require(bool b, const char *why) {
  if (!b)
    throw runtime_error(why);
}
uint64_t readn(int nbytes) {
  uint64_t v = 0;
  for (int k = 0; k < nbytes; k++) {
    int c = proof->get();
    require(c != EOF, "truncated proof");
    v |= uint64_t(c) << (8 * k);
  }
  return v;
}
void select_column(int c) {
  for (int d : support[c])
    syndrome[d] ^= 1;
  effect ^= labels[c];
}
void check_node(int weight) {
  require(visited < UINT64_MAX, "node counter overflow");
  ++visited;
  require(weight >= 1 && weight <= cap, "weight out of range");
  bool nonzero =
      any_of(syndrome.begin(), syndrome.end(), [](int v) { return v != 0; });
  // An actual logical invalidates any supplied opcode.
  require(nonzero || effect == 0, "logical counterexample");
  int kind = readn(1);
  if (kind == 'C') {
    require(!nonzero && effect == 0, "invalid closed leaf");
    return;
  }
  if (kind == 'W') {
    require(nonzero && weight == cap, "invalid budget leaf");
    return;
  }
  if (kind == 'D') {
    int d = readn(2);
    require(d < rows && syndrome[d], "dead detector not odd");
    for (int c : touches[d])
      require(!available[c], "dead detector has available column");
    return;
  }
  if (kind == 'P') {
    int count = readn(1);
    require(count > cap - weight && count <= rows, "insufficient packing");
    vector<int> marks, detectors;
    for (int i = 0; i < count; i++) {
      int d = readn(2);
      require(d < rows && syndrome[d], "packing detector not odd");
      require(find(detectors.begin(), detectors.end(), d) == detectors.end(),
              "repeated packing detector");
      detectors.push_back(d);
      for (int c : touches[d])
        if (available[c]) {
          require(!seen[c], "overlapping packing neighborhoods");
          seen[c] = 1;
          marks.push_back(c);
        }
    }
    for (int c : marks)
      seen[c] = 0;
    return;
  }
  require(kind == 'B', "unknown proof opcode");
  require(nonzero && weight < cap, "invalid branching state");
  int d = readn(2);
  require(d < rows && syndrome[d], "branch detector not odd");
  vector<int> choices;
  for (int c : touches[d])
    if (available[c])
      choices.push_back(c);
  require(!choices.empty(), "empty branch must use dead leaf");
  // All currently available incident columns must have a child, in input order.
  // Earlier candidates stay unavailable for later children. No child list is
  // trusted.
  for (int c : choices) {
    available[c] = 0;
    select_column(c);
    check_node(weight + 1);
    select_column(c);
  }
  for (int c : choices)
    available[c] = 1;
}

int main(int argc, char **argv) {
  try {
    require(argc == 7,
            "usage: kernel expected_matrix expected_cap checked_order "
            "expected_root_position expected_claim_token proof.gz");
    cap = stoi(argv[2]);
    int position = stoi(argv[4]);
    string token = argv[5];
    ifstream f(argv[1]);
    f >> rows >> logs >> n;
    require(bool(f) && rows >= 0 && rows < 65536 && logs >= 0 && logs <= 64 &&
                n >= 0 && cap >= 1 && cap < 255 && token.size() == 64,
            "matrix/header");
    support.resize(n);
    labels.resize(n);
    touches.resize(rows);
    available.resize(n);
    syndrome.resize(rows);
    seen.resize(n);
    for (int c = 0; c < n; c++) {
      string mask;
      int degree;
      f >> mask >> degree;
      require(bool(f) && !mask.empty() &&
                  mask.find_first_not_of("0123456789") == string::npos &&
                  degree >= 0 && degree <= rows,
              "column");
      size_t used = 0;
      labels[c] = stoull(mask, &used);
      require(used == mask.size(), "mask parse");
      require(logs == 64 || (labels[c] >> logs) == 0, "logical mask width");
      for (int k = 0; k < degree; k++) {
        int d;
        f >> d;
        require(bool(f) && d >= 0 && d < rows, "detector");
        require(find(support[c].begin(), support[c].end(), d) ==
                    support[c].end(),
                "duplicate detector");
        support[c].push_back(d);
        touches[d].push_back(c);
      }
    }
    string tail;
    require(!(f >> tail), "extra matrix tokens");
    ifstream o(argv[3]);
    int n2, nr;
    o >> n2 >> nr;
    require(bool(o) && n2 == n && nr >= 1 && nr <= n && position >= 0 &&
                position < nr,
            "order header");
    vector<int> keys(n), roots(nr);
    for (int &k : keys) {
      o >> k;
      require(bool(o) && k >= 0 && k < nr, "orbit key");
    }
    vector<unsigned char> root_seen(n, 0);
    for (int i = 0; i < nr; i++) {
      int &r = roots[i];
      o >> r;
      require(bool(o) && r >= 0 && r < n && !root_seen[r] && keys[r] == i,
              "root list");
      root_seen[r] = 1;
    }
    require(!(o >> tail), "extra order tokens");
    int root = roots[position];
    // The companion owns and independently derives the complete order/root
    // file. This kernel only returns CHUNK_VERIFIED, never a global exclusion.
    GzipReader reader(argv[6]);
    proof = &reader;
    for (char c : string("CDLT2"))
      require(readn(1) == uint64_t(c), "wrong magic");
    require(readn(2) == uint64_t(cap) && readn(4) == uint64_t(rows) &&
                readn(4) == uint64_t(logs) && readn(4) == uint64_t(n) &&
                readn(4) == uint64_t(nr) && readn(4) == uint64_t(position) &&
                readn(4) == uint64_t(root),
            "claim/root header mismatch");
    for (int k = 0; k < 32; k++) {
      string pair = token.substr(2 * k, 2);
      require(pair.find_first_not_of("0123456789abcdef") == string::npos,
              "token parse");
      require(readn(1) == stoul(pair, nullptr, 16), "claim token mismatch");
    }
    auto start = chrono::steady_clock::now();
    for (int c = 0; c < n; c++)
      available[c] = (c != root && keys[c] >= keys[root]);
    select_column(root);
    check_node(1);
    require(readn(1) == 'E', "missing footer");
    require(readn(8) == visited, "wrong node count");
    require(proof->get() == EOF, "trailing proof bytes");
    cout
        << "{\"status\":\"CHUNK_VERIFIED\",\"cap\":" << cap
        << ",\"root_position\":" << position << ",\"root\":" << root
        << ",\"nodes\":" << visited << ",\"seconds\":"
        << chrono::duration<double>(chrono::steady_clock::now() - start).count()
        << "}\n";
  } catch (exception &e) {
    cerr << "REJECT " << e.what() << "\n";
    return 2;
  }
}
