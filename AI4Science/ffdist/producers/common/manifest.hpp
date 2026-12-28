// Coverage manifests for the two-level pipeline.
// Level 1 writes <skeleton file>.manifest; Level 2 (lift2) refuses to run unless the manifest proves that the
// skeleton list is the COMPLETE output of an unsampled Level-1 run at cap >= W on the same E' code, with the
// same symmetry group as the prep bundle that produced the cmap used by lift2, and the file is byte-identical.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <string>
#include <map>

static std::string sha256_file(const std::string &path) {
    std::string cmd = "sha256sum '" + path + "'";   // P freeze : no /dev/null; stderr = the producer's log
    FILE *p = popen(cmd.c_str(), "r");
    if (!p) return "";
    char buf[129] = {0};
    if (fscanf(p, "%64s", buf) != 1) buf[0] = 0;
    pclose(p);
    std::string h(buf);
    return h.size() == 64 ? h : "";
}
#include <unistd.h>
#include <vector>
// Hash THIS process's executable: resolve /proc/self/exe in the calling process (inside popen the shell's own
// /proc/self would name sha256sum - defect found by ).
static std::string self_sha256() {
    char buf[4096]; ssize_t n = readlink("/proc/self/exe", buf, sizeof buf - 1);
    if (n <= 0) return "";
    buf[n] = 0;
    return sha256_file(buf);
}
// ORB_ORDER must be a permutation of 0..R-1 . Strict parse.
static bool parse_orb_order(const char *q, int R, std::vector<int> &rk) {
    rk.clear();
    while (*q) {
        char *e; long v = strtol(q, &e, 10);
        if (e == q || v < 0 || v >= R) return false;
        rk.push_back((int)v); q = e;
        if (*q == ',') { q++; if (!*q) return false; } else if (*q) return false;
    }
    if ((int)rk.size() != R) return false;
    std::vector<char> seen(R, 0);
    for (int x : rk) { if (seen[x]) return false; seen[x] = 1; }
    return true;
}

// key=value lines; first line must be the given magic
static bool read_kv(const std::string &path, const std::string &magic, std::map<std::string, std::string> &kv) {
    FILE *f = fopen(path.c_str(), "r");
    if (!f) return false;
    char line[4096];
    bool first = true;
    while (fgets(line, sizeof line, f)) {
        std::string s(line);
        while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back();
        if (first) { first = false; if (s != magic) { fclose(f); return false; } continue; }
        size_t e = s.find('=');
        if (e == std::string::npos) continue;
        std::string k = s.substr(0, e);
        if (kv.count(k)) { fclose(f); return false; }  // duplicate key (e.g. two status lines) => invalid manifest
        kv[k] = s.substr(e + 1);
    }
    fclose(f);
    return !first;
}

// Level-1 manifest writer. complete must be false for sampled runs (E1_TASKMOD > 1) or any abnormal end.
static void write_level1_manifest(const std::string &outfile, const std::string &code, const std::string &perms, int W,
                                  long long nodes, size_t nskel, bool complete, const std::string &mode) {
    std::string tmp = outfile + ".manifest.tmp";
    FILE *f = fopen(tmp.c_str(), "w");
    if (!f) { fprintf(stderr, "FATAL: cannot write manifest\n"); exit(20); }
    fprintf(f, "level1_manifest_v1\n");
    fprintf(f, "binary_sha256=%s\n", self_sha256().c_str());
    fprintf(f, "mode=%s\n", mode.c_str());
    fprintf(f, "code_sha256=%s\n", sha256_file(code).c_str());
    fprintf(f, "perms_sha256=%s\n", sha256_file(perms).c_str());
    fprintf(f, "W=%d\n", W);
    fprintf(f, "nodes=%lld\n", nodes);
    fprintf(f, "skeletons=%zu\n", nskel);
    fprintf(f, "skeleton_file_sha256=%s\n", sha256_file(outfile).c_str());
    fprintf(f, "status=%s\n", complete ? "COMPLETE" : "INCOMPLETE");
    if (fclose(f) != 0) { fprintf(stderr, "FATAL: cannot write manifest\n"); exit(20); }
    if (rename(tmp.c_str(), (outfile + ".manifest").c_str()) != 0) { fprintf(stderr, "FATAL: cannot rename manifest\n"); exit(20); }
}
