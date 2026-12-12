"""
Reference Python benchmark for the Wheel-60 Sieve of Atkin matching Primorial/SieveOfAtkin.lean
against the Sieve of Eratosthenes up to L = 1,000,000 (and 10,000,000).
Uses only the Python standard library.
"""

from __future__ import annotations

import math
import time


def sieve_of_atkin(limit: int) -> list[int]:
    if limit < 2:
        return []
    is_prime = bytearray(limit + 1)
    root = math.isqrt(limit)

    # Form 1: 4x^2 + y^2 = n, n mod 12 in {1, 5}
    for x in range(1, math.isqrt(limit // 4) + 1):
        xx4 = 4 * x * x
        for y in range(1, root + 1, 2):
            n = xx4 + y * y
            if n > limit:
                break
            r = n % 12
            if r == 1 or r == 5:
                is_prime[n] ^= 1

    # Form 2: 3x^2 + y^2 = n, n mod 12 == 7
    for x in range(1, math.isqrt(limit // 3) + 1, 2):
        xx3 = 3 * x * x
        for y in range(2, root + 1, 2):
            n = xx3 + y * y
            if n > limit:
                break
            if n % 12 == 7:
                is_prime[n] ^= 1

    # Form 3: 3x^2 - y^2 = n, x > y > 0, n mod 12 == 11
    for x in range(2, math.isqrt(limit // 2) + 1):
        xx3 = 3 * x * x
        y_start = 1 if (x & 1) == 0 else 2
        for y in range(y_start, x, 2):
            n = xx3 - y * y
            if n <= limit and n % 12 == 11:
                is_prime[n] ^= 1

    # Clear prime-square multiples
    for r in range(5, root + 1):
        if is_prime[r]:
            r2 = r * r
            for m in range(r2, limit + 1, r2):
                is_prime[m] = 0

    primes = []
    if limit >= 2:
        primes.append(2)
    if limit >= 3:
        primes.append(3)
    primes.extend(n for n in range(5, limit + 1, 2) if is_prime[n])
    return primes


def sieve_of_eratosthenes(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, v in enumerate(sieve) if v]


def main() -> None:
    print("Sieve of Atkin (Wheel-60, 3 forms) vs. Sieve of Eratosthenes")
    print(f"  {'Limit':>10s} | {'Count':>8s} | {'Last Prime':>10s} | {'Atkin (ms)':>10s} | {'Erat (ms)':>9s} | Exact Match")
    print("  " + "-" * 72)
    for limit in (10_000, 100_000, 1_000_000):
        t0 = time.perf_counter()
        pa = sieve_of_atkin(limit)
        ta = (time.perf_counter() - t0) * 1000.0

        t0 = time.perf_counter()
        pe = sieve_of_eratosthenes(limit)
        te = (time.perf_counter() - t0) * 1000.0

        assert pa == pe, f"Mismatch at limit={limit}"
        print(f"  {limit:10,d} | {len(pa):8,d} | {pa[-1]:10,d} | {ta:10.2f} | {te:9.2f} | YES")


if __name__ == "__main__":
    main()
