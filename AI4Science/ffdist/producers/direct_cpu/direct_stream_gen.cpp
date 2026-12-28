// Untrusted prototype proof producer. Binary trace has checker-validated
// leaves.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <zlib.h>
using namespace std;
int nd, no, nc, W;
vector<vector<int>> cols, inc;
vector<uint64_t> obs;
vector<int> freecol, cnt, odd;
vector<uint64_t> mark;
uint64_t epoch = 0, logical = 0, nodes = 0, counts[256] = {};
gzFile out;
unsigned char buffer[65536];
size_t buffered = 0;
void flush_output() {
  if (buffered && gzwrite(out, buffer, buffered) != (int)buffered)
    throw runtime_error("gzip write");
  buffered = 0;
}
uint64_t bydepth[256] = {};
void put(uint64_t x, int bytes) {
  for (int j = 0; j < bytes; j++) {
    buffer[buffered++] = x & 255;
    x >>= 8;
    if (buffered == sizeof(buffer))
      flush_output();
  }
}
void op(char c) {
  put(c, 1);
  counts[(unsigned char)c]++;
}
void toggle(int c) {
  for (int d : cols[c])
    odd[d] ^= 1;
  logical ^= obs[c];
}
void exclude(int c) {
  freecol[c] = 0;
  for (int d : cols[c])
    cnt[d]--;
}
void restore(int c) {
  freecol[c] = 1;
  for (int d : cols[c])
    cnt[d]++;
}
void dfs(int depth) {
  nodes++;
  bydepth[depth]++;
  vector<pair<int, int>> ds;
  for (int d = 0; d < nd; d++)
    if (odd[d])
      ds.push_back({cnt[d], d});
  if (ds.empty()) {
    if (logical)
      throw runtime_error("SAT: logical encountered");
    op('C');
    return;
  }
  int budget = W - depth;
  if (budget == 0) {
    op('W');
    return;
  }
  sort(ds.begin(), ds.end());
  if (ds.front().first == 0) {
    op('D');
    put(ds.front().second, 2);
    return;
  }
  if (epoch == UINT64_MAX) {
    fill(mark.begin(), mark.end(), 0);
    epoch = 0;
  }
  ++epoch;
  vector<int> packing;
  for (auto [degree, d] : ds) {
    bool hit = false;
    for (int c : inc[d])
      if (freecol[c] && mark[c] == epoch) {
        hit = true;
        break;
      }
    if (hit)
      continue;
    packing.push_back(d);
    for (int c : inc[d])
      if (freecol[c])
        mark[c] = epoch;
    if ((int)packing.size() > budget) {
      op('P');
      put(packing.size(), 1);
      for (int x : packing)
        put(x, 2);
      return;
    }
  }
  int pivot = ds.front().second;
  op('B');
  put(pivot, 2);
  vector<int> candidates;
  for (int c : inc[pivot])
    if (freecol[c])
      candidates.push_back(c);
  for (int c : candidates) {
    exclude(c);
    toggle(c);
    dfs(depth + 1);
    toggle(c);
  }
  for (int c : candidates)
    restore(c);
}

int main(int argc, char **argv) {
  try {
    if (argc != 7)
      throw runtime_error("usage: producer matrix cap order root_position "
                          "claim_token output.gz");
    ifstream f(argv[1]);
    f >> nd >> no >> nc;
    W = stoi(argv[2]);
    int position = stoi(argv[4]);
    string token = argv[5];
    if (!f || nd < 0 || nd >= 65536 || no < 0 || no > 64 || nc < 0 || W < 1 ||
        W >= 255 || token.size() != 64)
      throw runtime_error("header");
    cols.resize(nc);
    obs.resize(nc);
    inc.resize(nd);
    freecol.resize(nc);
    cnt.resize(nd);
    odd.resize(nd);
    mark.resize(nc);
    for (int j = 0; j < nc; j++) {
      int k;
      f >> obs[j] >> k;
      if (!f || k < 0 || k > nd)
        throw runtime_error("column");
      for (int i = 0; i < k; i++) {
        int d;
        f >> d;
        if (!f || d < 0 || d >= nd)
          throw runtime_error("detector");
        cols[j].push_back(d);
        inc[d].push_back(j);
      }
    }
    ifstream o(argv[3]);
    int n2, nr;
    o >> n2 >> nr;
    if (!o || n2 != nc || nr < 1 || position < 0 || position >= nr)
      throw runtime_error("order header");
    vector<int> keys(nc), roots(nr);
    for (auto &k : keys)
      o >> k;
    for (auto &r : roots)
      o >> r;
    if (!o)
      throw runtime_error("order");
    int r = roots[position];
    if (r < 0 || r >= nc)
      throw runtime_error("root");
    out = gzopen(argv[6], "wb1");
    if (!out)
      throw runtime_error("open");
    gzbuffer(out, 65536);
    for (char c : string("CDLT2"))
      put(c, 1);
    put(W, 2);
    put(nd, 4);
    put(no, 4);
    put(nc, 4);
    put(nr, 4);
    put(position, 4);
    put(r, 4);
    for (int k = 0; k < 32; k++) {
      string pair = token.substr(2 * k, 2);
      if (pair.find_first_not_of("0123456789abcdef") != string::npos)
        throw runtime_error("token");
      put(stoul(pair, nullptr, 16), 1);
    }
    auto start = chrono::steady_clock::now();
    for (int c = 0; c < nc; c++)
      freecol[c] = (c != r && keys[c] >= keys[r]);
    for (int d = 0; d < nd; d++) {
      cnt[d] = 0;
      odd[d] = 0;
      for (int c : inc[d])
        cnt[d] += freecol[c];
    }
    logical = 0;
    toggle(r);
    dfs(1);
    op('E');
    put(nodes, 8);
    flush_output();
    if (gzclose(out) != Z_OK)
      throw runtime_error("close gzip");
    cout
        << "{\"status\":\"PRODUCED_CHUNK\",\"root_position\":" << position
        << ",\"root\":" << r << ",\"nodes\":" << nodes << ",\"seconds\":"
        << chrono::duration<double>(chrono::steady_clock::now() - start).count()
        << ",\"records\":{";
    bool first = true;
    for (char c : string("BCWDP")) {
      if (!first)
        cout << ",";
      first = false;
      cout << "\"" << c << "\":" << counts[(int)c];
    }
    cout << "}}\n";
  } catch (exception &e) {
    cerr << e.what() << "\n";
    return 2;
  }
}
