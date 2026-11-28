"""Check the finite arithmetic in seed-chains.md with the standard library."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod

from verify import factor, forest, require


Z = 257


def v2(n):
    require(n != 0, "valuation of zero")
    n = abs(n)
    return (n & -n).bit_length() - 1


def check_run_identities():
    for u, j, h, child, base in product(
        (1, 2, 8, 16), (0, 1, 2), (1, 2, 7, 17), (3, 19), (1, 3, 7)
    ):
        multiplier = 2**u * Z**j
        value = child
        for _ in range(h):
            value = multiplier * value - 1
        power = multiplier**h
        numerator = power * (multiplier - 1) * (child * base) - (power - 1) * base
        denominator = (multiplier - 1) * base
        require(numerator == denominator * value, "compressed run")

    # Check the exceptional multiplier 2^16 = 1 (mod Z) by iteration.
    for bottom in range(1, Z):
        residue = bottom
        for step in range(1, bottom + 1):
            residue = (2**16 * residue - 1) % Z
            require((residue == 0) == (step == bottom), "run hitting zero")


def check_polynomial_shifts():
    # Expand the seed relation for one run above one leaf. Use independent
    # labels in the two realizations. This tests the product tracking without
    # assuming the raw numerical expressions themselves vanish.
    def terms(a, d, h, leaf_multiplier):
        power = d**h
        return (
            Z * power * d * leaf_multiplier, -Z * power * leaf_multiplier,
            -Z * power * d, Z * power, -Z * power, Z,
            -(2**a) * d, 2**a, -d, 1,
        )

    for d, other_d in product((2, 4, 2 * Z, 4 * Z**2), repeat=2):
        a, other_a = 24, 8
        h, other_h = 2, 5
        leaf, other_leaf = 8 * Z**2, 4 * Z
        first = terms(a, d, h, leaf)
        second = terms(other_a, other_d, other_h, other_leaf)
        for t in (Fraction(1, 2), Fraction(1), Fraction(3)):
            def shifted(x, y):
                return x * t**(v2(y) - v2(x))

            total = sum(shifted(x, y) for x, y in zip(first, second))
            d_t = shifted(d, other_d)
            power_t = shifted(d**h, other_d**other_h)
            leaf_t = shifted(leaf, other_leaf)
            denominator = d_t - 1
            numerator = power_t * denominator * (leaf_t - 1) - (power_t - 1)
            expected = Z * numerator - (shifted(2**a, 2**other_a) + 1) * denominator
            require(total == expected, "shifted Laurent identity")


def check_seven_links():
    for a in range(24, 2049, 16):
        root_product, remainder = divmod(2**a + 1, Z)
        require(remainder == 0 and root_product % 512 == Z, "root product residue")
        t = 1 + (root_product - 1) // 2**7
        require(1 + 2**7 * (t - 1) == root_product, "seven ordinary links")
        require((t + 1) * Z == 2**9 * (2**(a - 16) + 1), "shifted seed")
    require(factor(511) == {7: 1, 73: 1}, "excluded leaf")

    for child in range(3, 1024, 2):
        for weight in (1, Z, Z**2):
            parent = 2 * weight * child - 1
            h = v2(parent - 1)
            if 2 <= h <= 8:
                require(v2(child - 1) == h - 1, "descent at a unary vertex")
    require(pow(2, 24, 97) == 96, "Frobenius class at 97")


def check_local_examples():
    # A base of order r - 1 certifies primality. Trial-divide r - 1, which
    # factors cheaply for these rows, then test each prime divisor.
    rows = (
        (1, 5387233, 10481, 10),
        (2, 19895147681, 150609, 3),
        (3, 49463964001, 1457, 29),
        (4, 151194499157857, 17329, 5),
        (5, 92170143758215969, 41105, 7),
        (6, 1964516753641694881, 3409, 7),
    )
    for j, r, cofactor, witness in rows:
        require(pow(witness, r - 1, r) == 1, "Lucas power")
        for prime in factor(r - 1):
            require(gcd(pow(witness, (r - 1) // prime, r) - 1, r) == 1,
                    "Lucas order")
        a = (r - 1) // 4
        require(a % 16 == 8, "exponent residue")
        require(pow(2, a, Z) == Z - 1 and pow(2, a, Z**2) != Z**2 - 1,
                "seed valuation at 257")
        require(pow(2, a, r) == r - 1 and pow(2, a, r**2) != r**2 - 1,
                "simple root in the seed")
        require(r + 1 == 2 * Z**j * cofactor and cofactor % Z != 0,
                "root contribution")
        children, descendants = forest(cofactor, Z)
        require(prod(children) == cofactor and r not in descendants,
                "ordinary-prime subtree")

    shared_a = lcm(*((r - 1) // 4 for _, r, _, _ in rows[-2:]))
    seen = set()
    total = 0
    for j, r, cofactor, _ in rows[-2:]:
        require(pow(2, shared_a, r) == r - 1 and pow(2, shared_a, r**2) != r**2 - 1,
                "simple root in the common seed")
        _, descendants = forest(cofactor, Z)
        subtree = {r, *descendants}
        require(seen.isdisjoint(subtree), "overlapping displayed subtrees")
        seen.update(subtree)
        total += j + sum(weight for _, weight, _ in descendants.values())
    require(total == 12, "joint subtree valuation")
    require(shared_a % 16 == 8 and pow(2, shared_a, Z**2) != Z**2 - 1
            and pow(2, shared_a, Z) == Z - 1, "common binary seed")
    require(shared_a % 48 == 24 and pow(2, shared_a, 97) == 96
            and 98 % 49 == 0, "collision at another root")


if __name__ == "__main__":
    check_run_identities()
    check_polynomial_shifts()
    check_seven_links()
    check_local_examples()
    print("Passed run compression, exponent shifts, seven-link arithmetic, "
          "six certified root subtrees, and the twelve factors of 257 in "
          "two disjoint subtrees of a common excluded seed.")
