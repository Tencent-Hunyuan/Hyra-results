#!/usr/bin/env python3
"""Untrusted symmetry-witness construction for FFDist checkers.

Given a sparse parity-check and logical matrix `(m, k, n, supp, lab)` and a
column permutation `g`, computes its inverse `g^-1`, the induced detector
permutation `pi` and its inverse `pi^-1` by touch-set matching, and the GF(2)
logical transition matrices `(A, N)` satisfying `L_j(c) = (A L + N H)_j(g c)`.
Every witness produced here is independently re-checked by the Lean 4 checkers.
"""
from __future__ import annotations


def parse_matrix(text: str):
    t = text.split()
    m, k, n = int(t[0]), int(t[1]), int(t[2])
    i = 3
    supp, lab = [], []
    for _ in range(n):
        mask, deg = int(t[i]), int(t[i + 1])
        supp.append([int(x) for x in t[i + 2 : i + 2 + deg]])
        lab.append([j for j in range(k) if mask >> j & 1])
        i += 2 + deg
    return m, k, n, supp, lab


def closure(gens, n: int):
    ident = tuple(range(n))
    seen = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for p in frontier:
            for g in gens:
                q = tuple(g[p[c]] for c in range(n))
                if q not in seen:
                    seen.add(q)
                    new.append(q)
        frontier = new
    return sorted(seen)


def witness(m: int, k: int, n: int, supp, lab, g):
    gi = [0] * n
    for c in range(n):
        gi[g[c]] = c
    touch = [[] for _ in range(m)]
    for c in range(n):
        for d in supp[c]:
            touch[d].append(c)
    by = {}
    for d in range(m):
        by.setdefault(frozenset(touch[d]), []).append(d)
    p = [None] * m
    used = {key: 0 for key in by}
    for d in range(m):
        key = frozenset(g[c] for c in touch[d])
        lst = by[key]
        p[d] = lst[used[key]]
        used[key] += 1
    pinv = [0] * m
    for d in range(m):
        pinv[p[d]] = d
    Hr = [0] * m
    Lr = [0] * k
    for c in range(n):
        for d in supp[c]:
            Hr[d] |= 1 << c
        for j in lab[c]:
            Lr[j] |= 1 << c
    piv = {}
    for idx, row in enumerate(Hr + Lr):
        comb = 1 << idx
        while row:
            b = row.bit_length() - 1
            if b not in piv:
                piv[b] = (row, comb)
                break
            pr, pc = piv[b]
            row ^= pr
            comb ^= pc
    A, N = [], []
    for j in range(k):
        T = 0
        for c in range(n):
            if Lr[j] >> c & 1:
                T |= 1 << g[c]
        comb = 0
        while T:
            b = T.bit_length() - 1
            pr, pc = piv[b]
            T ^= pr
            comb ^= pc
        N.append([d for d in range(m) if comb >> d & 1])
        A.append([jj for jj in range(k) if comb >> (m + jj) & 1])
    return gi, p, pinv, A, N
