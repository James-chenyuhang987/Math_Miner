"""Enumerate an integer grid witness. The general theorem is verified separately in Lean."""

from collections import Counter
from itertools import combinations
from math import comb, gcd, isqrt


def histogram(n):
    k = isqrt(n) + 1
    points = [(i + 2*j, j) for i in range(k) for j in range(k)][:n]
    lines = {}
    for p, q in combinations(points, 2):
        a, b = p[1] - q[1], q[0] - p[0]
        scale = gcd(a, b) * (1 if a > 0 or (a == 0 and b > 0) else -1)
        a, b = a // scale, b // scale
        lines.setdefault((a, b, a*p[0] + b*p[1]), set()).update((p, q))
    return Counter(map(len, lines.values()))


def check(n):
    weights = histogram(n)
    t = (isqrt(n) - 1) // 3
    pairs = sum(comb(size, 2)*m for size, m in weights.items())
    mass = sum(max(0, size-t)*m for size, m in weights.items())
    if pairs != comb(n, 2) or mass <= 2*n:
        raise ValueError(f"Unexpected pair count or mass for n={n}")
    return t, mass, weights


if __name__ == "__main__":
    for n in [49, 50, 63, 64, 81, 100, 123]:
        t, mass, weights = check(n)
        print(f"n={n}, t={t}, mass={mass} > {2*n}, sizes={dict(sorted(weights.items()))}")
