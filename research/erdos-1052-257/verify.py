"""Check the arithmetic certificates and two known unitary-perfect examples.

Run with python3 verify.py. All comparisons use integers or exact fractions.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def factor(n):
    """Exact trial division for the small integers factored in this file."""
    require(n > 0, "factorization requires a positive integer")
    factors = Counter()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            n //= divisor
            factors[divisor] += 1
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        factors[n] += 1
    return factors


def prime(p):
    return factor(p) == {p: 1}


def floor_log(base, n):
    exponent = 0
    while n >= base:
        n //= base
        exponent += 1
    return exponent


def abundance(primes):
    return prod(Fraction(p + 1, p) for p in primes)


def forest(seed, z):
    """Return the simple roots and vertex data, rejecting a repeated prime."""
    vertices = {}

    def children(factors):
        simple = [p for p in factors if p not in (2, z)]
        require(all(factors[p] == 1 for p in simple), "squared simple prime")
        return simple

    def visit(p):
        require(p not in vertices, "two occurrences of a simple prime")
        factors = factor(p + 1)
        descendants = children(factors)
        vertices[p] = factors[2], factors[z], descendants
        for child in descendants:
            visit(child)

    roots = children(factor(seed))
    for p in roots:
        visit(p)
    return roots, vertices


def check_known_example(a, z, e, expected_split):
    # The two known examples below have exactly one repeated odd prime.
    left_roots, left = forest(2**a + 1, z)
    right_roots, right = forest(z**e + 1, z)
    require(2**a + 1 == z * prod(left_roots), "seed valuation")
    require(z**e + 1 == 2 * prod(right_roots), "odd seed roots")
    require(left.keys().isdisjoint(right), "overlapping forests")
    s = sum(j for _, j, _ in left.values())
    t = sum(j for _, j, _ in right.values())
    b = sum(u for u, _, _ in right.values())
    require((s, t, b) == expected_split and e == s + t + 1, "valuation balance")
    require(Fraction(z**e + 1, z**e) * abundance(right) ==
            Fraction(2**(b + 1), z**(s + 1)), "forest abundance")
    require(b == floor_log(2, z**(s + 1)), "dyadic cost")
    positive = sorted(j for _, j, _ in right.values() if j)
    for d in set(positive):
        def cut(p):
            u, j, descendants = right[p]
            weight = z**j if j < d else 0
            return 2**u * weight * prod(cut(q) for q in descendants) - 1

        h = prod(cut(r) for r in right_roots)
        difference = abs(2*h - 1)
        retained = sum(j for j in positive if j < d)
        require(difference % z**d == 0 and difference >= z**d, "cut congruence")
        require(difference <= (2*3**b + 1) * z**retained, "cut size")
    limit = floor_log(z, 2*3**b + 1)
    require(t <= (2**len(positive) - 1) * limit, "total bound")


def check_cut_forests():
    """Test branching and tied positive valuations on all ordered shapes of size three."""
    z = 3
    labels = list(product((1, 2), (0, 1, 2, 3)))
    tested = 0
    for parents in product((1, 2, 3), (2, 3), (3,)):
        # 3 represents the outside of the forest. Every child precedes its parent.
        for vertices in product(labels, repeat=3):
            def root_product(threshold):
                values = [1, 1, 1, 1]
                for p, (u, j) in enumerate(vertices):
                    weight = z**j if j < threshold else 0
                    values[parents[p]] *= 2**u * weight * values[p] - 1
                return values[3]

            actual = root_product(4)
            b = sum(u for u, _ in vertices)
            for d in {j for _, j in vertices if j}:
                truncated = root_product(d)
                retained = sum(j for _, j in vertices if j < d)
                require((truncated - actual) % z**d == 0, "synthetic cut congruence")
                require(abs(truncated) <= 3**b * z**retained, "synthetic cut size")
                if (2*actual - 1) % z**d == 0:
                    require(d <= retained + floor_log(z, 2*3**b + 1), "synthetic gap")
            tested += 1
    return tested


def check_abundance():
    candidates = [257*m - 1 for m in range(2, 12, 2)]
    require(all(not prime(p) for p in candidates), "small contributing prime")
    for omitted, expected in [(11, Fraction(128, 65)), (5, Fraction(384, 221))]:
        groups = {1: [], 2: [], 3: []}
        for p in range(3, 100, 2):
            if p != omitted and prime(p):
                cost = factor(p + 1)[2]
                groups[min(cost, 3)].append(p)
        require(all(len(g) >= 7 // c for c, g in groups.items()), "prefix too short")
        best = max(abundance(groups[1][:i] + groups[2][:j] + groups[3][:k])
                   for i, j, k in product(range(8), range(4), range(3))
                   if i + 2*j + 3*k <= 7)
        require(best == expected, "cost-seven maximum")
    z = 257
    upper = (1 + Fraction(1, z*z)) * Fraction(128, 65) * Fraction(3001, 3000)**16
    require(upper < Fraction(2**17, z*z) < Fraction(512, z), "abundance gap")
    require(floor_log(2, z) == 8 and floor_log(2, z*z) == 16, "small-case costs")
    require(floor_log(z, 2*3**16 + 1) == 3, "cutoff estimate")
    require(1 + 1 + 3*(2**8 - 1) == 767 < 1024, "exponent bound")


def check_exponent_sieve():
    z = 257
    # Each triple gives a seed divisor, forced simple primes to expand in
    # order, and the ordinary odd prime whose square is thereby forced.
    rows = [
        (25, [], 5),
        (17, [17], 3),
        (193, [193, 97], 7),
        (97, [97], 7),
        (65537, [65537], 3),
        (769, [769, 5, 11], 3),
        (7681, [7681, 23, 167], 3),
        (25601, [25601, 17], 3),
        (40961, [40961, 6827], 3),
    ]
    for h, (divisor, expand, collision) in enumerate(rows, 1):
        require(pow(z, 2**h, divisor) == divisor - 1, "seed divisibility")
        sources = factor(divisor)
        require(len(expand) == len(set(expand)), "source used twice")
        for p in expand:
            require(p not in (2, z) and prime(p) and sources[p] > 0,
                    "successor of an unforced simple prime")
            sources.update(factor(p + 1))
        require(prime(collision) and collision not in (2, z) and
                sources[collision] >= 2, "missing square contradiction")


if __name__ == "__main__":
    check_known_example(1, 3, 2, (0, 1, 1))     # 90
    check_known_example(18, 5, 4, (2, 1, 6))    # fifth known unitary perfect number
    forest_cases = check_cut_forests()
    check_abundance()
    check_exponent_sieve()
    print(f"Passed: two unitary-perfect examples, {forest_cases} labeled forests, "
          "both abundance maxima, the strict gap, "
          "and nine exponent-sieve certificates.")
