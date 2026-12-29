#!/usr/bin/env python3
"""Check that the Mathon-Shearer colouring M(797) has no monochromatic K_11.  Standard library only; a few seconds.

M(797) has 1596 vertices: A_x = x and B_x = 797 + x for x in Z/797, a = 1594 and b = 1595.
A_x A_y and B_x B_y are red if x - y is a nonzero square mod 797, A_x B_y is red if x != y and x - y is not a square,
a is red to every A_x, b is red to every B_x, and all other pairs are blue.

The script checks that three maps preserve the colours and that together they move every vertex to a.  So it is enough to
search the cliques that contain a.  The maps that fix a then reduce the choice of the second vertex (and of the third,
where a scaling fixes the first two) to a few cases, and in each case the rest is searched completely.
"""
import sys

Q = 797
N = 2 * Q + 2


def fail(text):
    print('CHECK: FAIL')
    print(text)
    sys.exit(1)


square = [pow(x, (Q - 1) // 2, Q) == 1 for x in range(Q)]


def red(u, v):
    if u > v:
        u, v = v, u
    if v >= 2 * Q:
        return 0 if u >= 2 * Q else int((u < Q) == (v == 2 * Q))
    d = (u % Q - v % Q) % Q
    return int(d != 0 and square[d] == ((u < Q) == (v < Q)))


M = [[0 if u == v else red(u, v) for v in range(N)] for u in range(N)]

# the three maps: x -> x + 1, x -> s x for a square s, and x -> -1/x
inverse = [0] + [pow(x, Q - 2, Q) for x in range(1, Q)]
s = next(x for x in range(2, Q) if square[x] and all(pow(x, (Q - 1) // 2 // p, Q) != 1 for p in (2, 199)))


def invert(g):
    if g >= 2 * Q:
        return 0 if g == 2 * Q else Q
    x, in_a = g % Q, g < Q
    if x == 0:
        return 2 * Q if in_a else 2 * Q + 1
    y = -inverse[x] % Q
    return y if in_a == square[x] else Q + y


shift = [(g % Q + 1) % Q + Q * (g // Q) if g < 2 * Q else g for g in range(N)]
scale = [(g % Q * s) % Q + Q * (g // Q) if g < 2 * Q else g for g in range(N)]
maps = [shift, scale, [invert(g) for g in range(N)]]
for p in maps:
    if sorted(p) != list(range(N)) or any(M[p[u]][p[v]] != M[u][v] for u in range(N) for v in range(u)):
        fail('a map does not preserve the colours')


def orbit(start, gens):
    seen, todo = {start}, [start]
    while todo:
        g = todo.pop()
        for p in gens:
            if p[g] not in seen:
                seen.add(p[g])
                todo.append(p[g])
    return seen


if len(orbit(0, maps)) != N:
    fail('the maps do not move every vertex to a')

near = {(c, u): sum(1 << v for v in range(N) if v != u and M[u][v] == c) for c in (0, 1) for u in range(N)}


def clique(c, cand, need):
    """Is there a clique of colour c with `need` vertices inside `cand`?"""
    if need == 0:
        return True
    while cand.bit_count() >= need:
        left, classes = cand, 0                      # a greedy colouring bounds the size of a clique
        while left and classes < need:
            classes += 1
            q = left
            while q:
                b = q & -q
                v = b.bit_length() - 1
                left ^= b
                q = (q ^ b) & ~near[c, v]
        if classes < need:
            return False
        b = cand & -cand
        cand ^= b
        if clique(c, cand & near[c, b.bit_length() - 1], need - 1):
            return True
    return False


base = 2 * Q                                         # the vertex a, fixed by shift and scale
for c in (0, 1):
    left = {v for v in range(N) if v != base and M[base][v] == c}
    while left:
        v = min(left)
        left -= orbit(v, maps[:2])
        common = near[c, base] & near[c, v]
        if scale[v] != v:
            if clique(c, common, 9):
                fail('monochromatic K_11')
            continue
        done = 0
        for w in range(N):                           # scale fixes a and v: one w from each of its orbits is enough
            if common >> w & 1 and not done >> w & 1:
                g = w
                while not done >> g & 1:
                    done |= 1 << g
                    g = scale[g]
                if clique(c, common & near[c, w], 8):
                    fail('monochromatic K_11')
        if common & ~done:
            fail('orbits')
print('M(797) has 1596 vertices and no monochromatic K_11')
print('CHECK: PASS')
