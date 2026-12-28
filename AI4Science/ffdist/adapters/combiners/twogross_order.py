#!/usr/bin/env python3
"""UNTRUSTED orbit order for the two-level checker (checked by groupOK: key invariance under G and root cover).
usage: twogross_order.py PERMS ORB_ORDER OUT     (ORB_ORDER e.g. 3,4,2,0,1, '-' = none)
Same computation as e1tr3: orbit index by min member, then ordk[c] = rk[ordk[c]], roots[rk[j]] = old roots[j].
Writes OUT: 'n nroots', the n keys, the roots (root i has key i)."""
import sys
perms, orb, out = sys.argv[1:4]
t = open(perms).read().split(); ng, n = int(t[0]), int(t[1])
G = [list(map(int, t[2 + j * n:2 + (j + 1) * n])) for j in range(ng)]
ordk = [-1] * n; roots = []
for c in range(n):
    if ordk[c] < 0:
        i = len(roots); roots.append(c)
        for g in G: ordk[g[c]] = i
if orb != '-':
    rk = list(map(int, orb.split(','))); assert sorted(rk) == list(range(len(roots)))
    ordk = [rk[k] for k in ordk]; nr = [0] * len(roots)
    for j, r in enumerate(roots): nr[rk[j]] = r
    roots = nr
assert all(ordk[r] == i for i, r in enumerate(roots))
open(out, 'w').write(f'{n} {len(roots)}\n' + ' '.join(map(str, ordk)) + '\n' + ' '.join(map(str, roots)) + '\n')
print(n, len(roots), roots)
