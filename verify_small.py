from itertools import combinations
from math import comb

def edges_of_path(n):
    return [(i, i + 1) for i in range(n - 1)]

def flood_complements(n, edges):
    neighbors = [0] * n
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    full = (1 << n) - 1
    counts = [0] * (n + 1)
    for initial in range(1 << n):
        wet = initial
        while wet != full:
            before = wet
            for i, neighborhood in enumerate(neighbors):
                if not (wet >> i & 1) and (wet & neighborhood).bit_count() >= 2:
                    wet |= 1 << i
            if wet == before:
                break
        if wet == full:
            counts[n - initial.bit_count()] += 1
    return tuple(counts)

def multiply(p, q, degree):
    out = [0] * (degree + 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q[:degree + 1 - i]):
            out[i + j] += a * b
    return tuple(out)

def support(d):
    candidates = list(combinations(range(d), 2))
    return {
        flood_complements(d, [e for i, e in enumerate(candidates) if mask >> i & 1])
        for mask in range(1 << len(candidates))
    }

max_n = 18
path = {n: flood_complements(n, edges_of_path(n)) for n in range(1, 10)}
for n in range(10, max_n + 1):
    path[n] = tuple(comb(n - 1 - i, i) if 2*i <= n-1 else 0 for i in range(n+1))
for n in range(2, 10):
    assert path[n] == tuple(comb(n - 1 - i, i) if 2*i <= n-1 else 0 for i in range(n+1))

hits = []
tests = 0
for d in range(7):
    spectra = support(d)
    for n in range(d + 1, max_n + 1):
        m = n - d
        realized = any(multiply(path[m], q, n) == path[n] for q in spectra)
        ratio = n // m
        predicted = d == 0 or (m, n) == (1, 2) or (
            m >= 3 and n % m == 0 and ratio & (ratio - 1) == 0
        )
        assert realized == predicted, (m, n)
        if realized and d:
            hits.append((m, n))
        tests += 1
    print(f"|H|={d}: {len(spectra)} distinct polynomials", flush=True)
print(tests, "pairs checked; nontrivial realizable pairs:", hits)
