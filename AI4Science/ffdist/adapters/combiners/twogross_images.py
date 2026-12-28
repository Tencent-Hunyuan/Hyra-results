#!/usr/bin/env python3
"""UNTRUSTED image list for the L2 stream (image form X6/X7): line idx = l*|G| + w holds sorted(G[w].g applied to
list entry l), in the order tl2check --l2s computes y itself (y from the trace header is never used).
usage: twogross_images.py E.matrix E.witness list.txt OUT"""
import sys
em, ew, lst, out = sys.argv[1:5]
m, k, n = map(int, open(em).read().split()[:3])
t = open(ew).read().split(); cnt = int(t[0]); i = 1; G = []
for _ in range(cnt):
    g = list(map(int, t[i:i + n])); i += 2 * n + 2 * m
    for _ in range(2 * k):
        i += 1 + int(t[i])
    G.append(g)
assert i == len(t)
L = []; t = open(lst).read().split(); i = 0
while i < len(t):
    ln = int(t[i]); L.append(sorted(map(int, t[i + 1:i + 1 + ln]))); i += 1 + ln
with open(out, 'w') as f:
    for l in L:
        for g in G:
            y = sorted(g[c] for c in l); f.write(f"{len(y)} {' '.join(map(str, y))}\n")
print(len(L), len(G), len(L) * len(G))
