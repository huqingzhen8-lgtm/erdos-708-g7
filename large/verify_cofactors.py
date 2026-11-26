"""Check the final four slots at M = 12348, using exact integer and rational arithmetic."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import isqrt

THRESHOLD = 12348
PRIME_FACTORS = {1: (), 2: (2,), 3: (3,), 4: (2, 2), 5: (5,), 6: (2, 3)}


@lru_cache(None)
def fits(factors, capacities):
    if not factors:
        return True
    first = factors[0]
    for i, capacity in enumerate(capacities):
        if capacity < first:
            continue
        remaining = list(capacities)
        remaining[i] //= first
        if fits(factors[1:], tuple(sorted(remaining))):
            return True
    return False


def upper_bounds(coefficients):
    bounds = []
    for c in coefficients:
        effective = max(c, coefficients[2])  # Each prime divides at least three distinct labels.
        large = Fraction(7, effective * effective)
        small = min(large, Fraction(1, c))
        bounds.extend((large, small))
    return tuple(sorted(bounds, reverse=True)[:4])


def capacities_at_threshold(order, first_slot):
    capacities = []
    for k, ratio in enumerate(order, start=first_slot):
        radicand = (THRESHOLD * ratio.denominator) // (k * k * ratio.numerator)
        capacities.append(isqrt(radicand))
    return tuple(sorted(capacities))


if __name__ == "__main__":
    for n in (7,):
        count = 0
        for coefficients in combinations_with_replacement(range(1, 7), n):
            factors = tuple(sorted((p for c in coefficients for p in PRIME_FACTORS[c]), reverse=True))
            orders = set(permutations(upper_bounds(coefficients)))
            if not any(fits(factors, capacities_at_threshold(order, n - 1)) for order in orders):
                raise AssertionError((coefficients, factors))
            count += 1
        print(f"{n} inputs: {count} coefficient multisets passed at M={THRESHOLD}")
