"""Find and independently check a cumulative-gcd factorization."""
from collections import Counter
from functools import lru_cache
from math import gcd, prod


def find_slots(maximum, moduli):
    exponents = Counter()
    for modulus in moduli:
        n = modulus
        p = 2
        while p * p <= n:
            while n % p == 0:
                exponents[p] += 1
                n //= p
            p += 1
        if n > 1:
            exponents[n] += 1

    divisors = [1]
    for prime, exponent in exponents.items():
        level = divisors.copy()
        for _ in range(exponent):
            level = [d * prime for d in level if d * prime <= maximum]
            divisors.extend(level)
    divisors.sort(reverse=True)

    @lru_cache(None)
    def search(target, slots):
        if target <= maximum:
            return (target,)
        if slots <= 1 or target > maximum ** slots:
            return ()
        remaining_bound = maximum ** (slots - 1)
        for divisor in divisors:
            quotient, remainder = divmod(target, divisor)
            if quotient > remaining_bound:
                break
            if remainder or gcd(quotient, divisor) > maximum // slots:
                continue
            prefix = search(quotient, slots - 1)
            if prefix:
                return prefix + (divisor,)
        return ()

    return search(prod(moduli), 9)


def verify_slots(maximum, moduli, factors):
    if len(moduli) != 7 or len(set(moduli)) != 7 or min(moduli) < 2 or max(moduli) != maximum:
        raise ValueError(("invalid original set", maximum, moduli))
    if not 1 <= len(factors) <= 9:
        raise ValueError(("invalid slot count", maximum, moduli, factors))
    paid = 1
    for index, factor in enumerate(factors, 1):
        if not 1 <= factor <= maximum or gcd(paid, factor) > maximum // index:
            raise ValueError(("invalid slot", maximum, moduli, factors, index))
        paid *= factor
    if paid != prod(moduli):
        raise ValueError(("incorrect product", maximum, moduli, factors))
