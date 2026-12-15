"""Finite sanity check of the profile count and quotient/remainder encoding.

One bit per unordered pair. At each step the first uncovered pair must belong to
exactly one of the available blocks. This visits all pairwise balanced designs on
a labelled point set, but only keeps distinct decreasing lists of block sizes.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, isqrt, prod


def profiles(n):
    pairs = {p: 1 << i for i, p in enumerate(combinations(range(n), 2))}
    choices = {bit: [] for bit in pairs.values()}
    for k in range(2, n + 1):
        for block in combinations(range(n), k):
            bits = [pairs[p] for p in combinations(block, 2)]
            mask = sum(bits)
            for bit in bits:
                choices[bit].append((mask, k))

    @cache
    def visit(left):
        if not left:
            return {()}
        found = set()
        for mask, k in choices[left & -left]:
            if left & mask == mask:
                for rest in visit(left ^ mask):
                    found.add(tuple(sorted((*rest, k), reverse=True)))
        return found

    result = visit(sum(pairs.values()))
    visit.cache_clear()
    return result


def check(n, s, shapes):
    """Check the two incidence bounds and recover every size from its code."""
    bases = {k: s * s // k + 1 for k in range(1, s + 1)}
    assert prod(k * b for k, b in bases.items()) <= (2 * s * s)**s
    codes = set()
    for xs in shapes:
        assert sum(comb(k, 2) for k in xs) == comb(n, 2)
        assert sum(k*k for k in xs) <= 2 * n * n
        assert sum(max(k - s, 0) for k in xs) <= n
        counts = Counter(xs)
        digits = tuple(counts[k] % b for k, b in bases.items())
        packet = []
        for k, m in counts.items():
            symbol = 2 * k - 1 if k <= s else 2 * (k - s)
            packet.extend([symbol] * (m // bases.get(k, 1)))
        assert sum(packet) <= 6 * n
        packet.extend([1] * (6 * n - sum(packet)))
        partition = tuple(sorted(packet))
        assert sum(partition) == 6 * n
        codes.add((digits, partition))
        decoded = Counter({k: digits[k - 1] for k in bases})
        for j in partition:
            if j != 1:
                k = (j + 1) // 2 if j % 2 else s + j // 2
                decoded[k] += bases.get(k, 1)
        assert tuple(sorted(decoded.elements(), reverse=True)) == xs
    assert len(codes) == len(shapes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that Python checks all assertions.")
    expected = (1, 1, 2, 3, 5, 9, 17, 29, 56)
    for n, total in enumerate(expected, 1):
        shapes = profiles(n)
        assert len(shapes) == total
        for s in range(isqrt(n - 1) + 1, n + 2):
            check(n, s, shapes)
        print(f"n={n}  F(n)={len(shapes)}", flush=True)
