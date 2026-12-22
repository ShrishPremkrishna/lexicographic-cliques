#!/usr/bin/env python3
"""Finite checks for the paper (Python 3, standard library, a few seconds). Not part of any proof.

A triple system embeds in a lexicographic power of an edge if and only if its points have a nonconstant
colouring with three colours in which every edge has one colour or three, and every colour class again
has this property. It is locally lexicographic if its edges have bijections g onto the three roles that
agree on common pairs, such that every clique of covered pairs has a map f as in Lemma 3.1.
"""
import itertools
import random

product, combinations, permutations = itertools.product, itertools.combinations, itertools.permutations


def splitting_map(K, lam, q):
    """A nonconstant f with lam(x, y) = (f(x), f(y)) whenever f(x) != f(y), or None."""
    for f in product(range(q), repeat=len(K)):
        if len(set(f)) > 1 and all(f[i] == f[j] or lam[K[i], K[j]] == (f[i], f[j])
                                   for i in range(len(K)) for j in range(i)):
            return f
    return None


def embeds(E, V):
    """Does the triple system embed in a lexicographic power of an edge?"""
    V = list(V)
    E = [e for e in E if set(e) <= set(V)]
    if not E:
        return True
    for f in product(range(3), repeat=len(V) - 1):
        f = dict(zip(V, (0,) + f))
        if len(set(f.values())) > 1 and all(len({f[x] for x in e}) != 2 for e in E):
            return all(embeds(E, [v for v in V if f[v] == c]) for c in range(3))
    return False


def cliques(V, E):
    adj = {v: {x for e in E if v in e for x in e} - {v} for v in V}
    out = []

    def grow(c, cand):
        if len(c) > 1:
            out.append(c)
        for k, v in enumerate(cand):
            grow(c + [v], [w for w in cand[k + 1:] if w in adj[v]])
    grow([], sorted(V))
    return out


def locally_lexicographic(E, V):
    last = {frozenset(p): i for i, e in enumerate(E) for p in combinations(e, 2)}
    due = [[] for _ in E]
    for K in cliques(V, E):
        due[max(last[frozenset(p)] for p in combinations(K, 2))].append(K)

    def search(i, lam):
        if i == len(E):
            return True
        for g in permutations(range(3)):
            new = {(E[i][s], E[i][t]): (g[s], g[t]) for s, t in permutations(range(3), 2)}
            if all(lam.get(k, v) == v for k, v in new.items()):
                both = {**lam, **new}
                if all(splitting_map(K, both, 3) for K in due[i]) and search(i + 1, both):
                    return True
        return False
    return search(0, {})


def covers_pairs(E, V):
    return len({frozenset(p) for e in E for p in combinations(e, 2)}) == len(V) * (len(V) - 1) // 2


def check(name, got, want):
    print("ok  " if got == want else "FAIL", name, got)
    assert got == want


# Theorem 1.2 and the Fano plane
fano = [(1, 2, 5), (3, 4, 5), (1, 3, 6), (2, 4, 6), (1, 4, 7), (2, 3, 7), (5, 6, 7)]
for name, E in ("Fano plane minus a line", fano[:6]), ("Fano plane", fano):
    check(name + " embeds", embeds(E, range(1, 8)), False)
    check(name + " locally lexicographic", locally_lexicographic(E, range(1, 8)), False)

# The triple system T of Section 5
W = list(product((1, 2, 3), repeat=2))
B = [e for e in combinations(W, 3)
     if len({w[0] for w in e}) == 3 or (len({w[0] for w in e}) == 1 and len({w[1] for w in e}) == 3)]
u, v, u2 = (1, 1), (2, 1), (1, 0)
B2 = [e for e in B if not {u, v} <= set(e)]
T = B2 + [tuple(u2 if x == u else x for x in e) for e in B2 if u in e] + [(u, u2, v)]
check("edges removed from B", len(B) - len(B2), 3)
check("B embeds", embeds(B, W), True)
check("T covers pairs", covers_pairs(T, W + [u2]), True)
check("T embeds", embeds(T, W + [u2]), False)

# Steiner triple systems
affine = [e for e in combinations(product(range(3), repeat=2), 3) if all(sum(x[i] for x in e) % 3 == 0 for i in (0, 1))]
check("affine plane of order 3 embeds", embeds(affine, product(range(3), repeat=2)), True)
cyclic = [tuple(sorted((i + a) % 13 for a in b)) for i in range(13) for b in ((0, 1, 4), (0, 2, 7))]
check("cyclic system on 13 points covers pairs", covers_pairs(cyclic, range(13)), True)
check("cyclic system on 13 points embeds", embeds(cyclic, range(13)), False)

# The triple system on eleven points
eleven = [(0, 1, 3), (0, 2, 4), (1, 2, 5), (4, 5, 6), (3, 5, 7), (1, 6, 8), (0, 7, 9), (5, 9, 10), (2, 6, 9), (7, 8, 10)]
check("eleven points embeds", embeds(eleven, range(11)), False)
check("eleven points locally lexicographic", locally_lexicographic(eleven, range(11)), True)


# Lemma 3.1 on random cliques. With the rule (2) every clique splits. Without it many do not.
def random_clique(k, L, m, q, rule):
    w = [tuple(random.randrange(m) for _ in range(L)) for _ in range(k)]
    role, symbol, lam = {}, {}, {}
    for x, y in permutations(range(k), 2):
        S = tuple(i for i in range(L) if w[x][i] == w[y][i])
        a, b = (role.setdefault((S, z), random.randrange(q)) for z in (x, y))
        if a == b:
            return None
        lam[x, y] = a, b
        if rule and any(symbol.setdefault((i, w[x][i], y), (a, b)) != (a, b) for i in range(L) if i not in S):
            return None
    return lam


random.seed(1)
for rule in True, False:
    total = bad = 0
    for _ in range(150000):
        k, L, m, q = random.choice((3, 4, 5, 6)), random.choice((1, 2, 3)), random.choice((2, 3)), random.choice((2, 3))
        lam = random_clique(k, L, m, q, rule)
        if lam:
            total += 1
            bad += splitting_map(range(k), lam, q) is None
    print("ok  " if (bad == 0) == rule else "FAIL", "random cliques", "with" if rule else "without", "the rule:", total, "of which do not split:", bad)
    assert (bad == 0) == rule
