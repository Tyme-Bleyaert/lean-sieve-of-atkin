# lean-sieve-of-atkin

This repository contains a Lean 4 and Mathlib formalization of the Sieve of Atkin and a library of primorial wheel prime-finding algorithms. It covers all 16 coprime Wheel-60 strands and includes an executable bit-flipping sieve proved equivalent to `Nat.Prime`.

Author: Tyme Bleyaert. Licensed under the [Apache License 2.0](LICENSE).

Proof drafting and Lean 4 implementation were developed with AI assistance. All 171 public declarations are machine-checked by Lean 4 with zero sorrys and standard axioms only.

## Sieve of Atkin

The formalization proves all three quadratic-form parity theorems from Atkin and Bernstein (*Math. Comp.* 73, 2004) and combines them into an executable Wheel-60 sieve.

- Theorem 6.1 in `Primorial/NearestAndAtkin.lean` handles `4x² + y² = n` on the 8 strands `r ∈ {1, 13, 17, 29, 37, 41, 49, 53}` using Gaussian integers `ℤ[i]`.
- Theorem 6.2 in `Primorial/AtkinForm2.lean` handles `3x² + y² = n` on the 4 strands `r ∈ {7, 19, 31, 43}`. The proof builds a self-contained Euclidean domain `EisensteinInt` over `ℤ[ω]` with integer rounding.
- Theorem 6.3 in `Primorial/AtkinForm3.lean` handles `3x² - y² = n` with `x > y > 0` on the 4 strands `r ∈ {11, 23, 47, 59}`. The proof builds `ZSqrt3` over `ℤ[√3]`, defines integer fundamental domains for the unit group `⟨±(2 + √3)⟩`, and applies quadratic reciprocity.
- The executable sieve `sieveOfAtkin` in `Primorial/SieveOfAtkin.lean` flips bits in an `Array Bool` across all three quadratic forms and clears prime-square multiples. Four theorems verify its output for every `L : ℕ`:
  - `sieveOfAtkin_mem_iff_prime : n ∈ sieveOfAtkin L ↔ n ≤ L ∧ n.Prime`
  - `sieveOfAtkin_sorted : (sieveOfAtkin L).Pairwise (· < ·)`
  - `sieveOfAtkin_nodup : (sieveOfAtkin L).Nodup`
  - `sieveOfAtkin_length : (sieveOfAtkin L).length = Nat.primeCounting L`

## Primorial wheel modules

- `Primorial/Basic.lean` proves primorial wheel decomposition, affine collision criteria, and strand equidistribution from Dirichlet's theorem and the Prime Number Theorem.
- `Primorial/WheelJump.lean` implements the constant-time Wheel-30 mask `wheel30Mask`, the survivor counter `phi30`, and the forward and backward strand hoppers `nextWheel30` and `prevWheel30`. It also proves Miller-Rabin strong-witness soundness, Proth's theorem, and Lucas primality.
- `Primorial/MeisselShortcut.lean` formalizes Legendre and Meissel-Lehmer prime-counting identities and prime-jumping reductions.
- `Primorial/ShortcutFrontier.lean` defines oracle-call cost interfaces and proves conditional reductions (note: abstract `cost` fields are oracle-call accounting metadata rather than a Turing-machine step semantics; concrete primality-test counts are tracked directly by `wheel30WalkNextPrimeWithTests`).
- `Primorial/Barriers.lean` proves strand aperiodicity, a no-polynomial prime barrier, and wave-period asymptotics.
- `Primorial/FactoringWaves.lean` equates hitting waves with `primeFactors` and formalizes square-congruence splitting and Shor-style period factoring.
- `Primorial/NearestAndAtkin.lean` proves that the two-sided Wheel-30 hopper `nearestWheel30PrimeWithTests` returns a nearest prime for every `n : ℕ`, alongside Atkin Theorem 6.1.

## Verification

The library targets `leanprover/lean4:v4.37.0-rc2` with Mathlib `v4.37.0-rc2`. Every public declaration depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`, custom axioms, or `native_decide`.

In Lean's `#eval` bytecode interpreter, `sieveOfAtkin` matches trial division up to 10,000, finding 25 primes up to 100, 168 up to 1,000, and 1,229 up to 10,000. At larger limits in `#eval`, it finds 9,592 primes up to 100,000, with largest prime 99,991, in 139 ms. It finds 78,498 primes up to 1,000,000, with largest prime 999,983, in 1,372 ms.

## Building

```bash
lake exe cache get
lake build Primorial
```

## Benchmarks

Executable benchmarks live in `bench/`:

- `bench/bench_atkin.lean`: Lean `#eval` check against trial division up to 10,000 and timings up to 1,000,000 (`lake env lean bench/bench_atkin.lean`).
- `bench/bench_atkin.py`: Pure-stdlib Python Wheel-60 Sieve of Atkin vs. Sieve of Eratosthenes up to 1,000,000 (`python bench/bench_atkin.py`).

## License

Copyright (c) 2026 Tyme Bleyaert. Released under the [Apache License 2.0](LICENSE).
