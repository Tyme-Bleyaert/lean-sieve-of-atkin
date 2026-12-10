/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Primorial.Basic
import Primorial.ShortcutFrontier

/-!
# Hitting Waves and Integer Factorization

This module formalizes the exact duality between prime exclusion waves and integer factoring:

1. **Hitting Waves = Prime Factors (`mem_hittingWaves_iff_mem_primeFactors`,
   `hittingWaves_eq_singleton_iff_prime`)**:
   - On every active strand `N = r + M * j` (`r.Coprime M`), the set of prime waves hitting `(r, j)`
     is literally `N.primeFactors`.
   - Finding an unhit stone (`N ≥ 2` with no smaller hitting wave) is primality; naming the waves
     that hit a composite stone is factoring.

2. **The Square-Root Split Engine (`sq_modEq_split`, `sq_modEq_names_hittingWave`)**:
   - Any nontrivial congruence `x^2 ≡ y^2 [MOD N]` (`x ≢ ±y [MOD N]`) immediately exposes a
     nontrivial divisor `Nat.gcd (x - y) N` — the core mechanism behind Quadratic Sieve, GNFS,
     and Shor's algorithm.

3. **Shor's Classical Period-to-Factor Reduction (`shor_period_split`, `shorSplit`)**:
   - Knowing an even period `2 * k` of the multiplicative wave `t ↦ a^t mod N` with
     `a^k ≢ ±1 [MOD N]` immediately splits `N` via `Nat.gcd (modPow a k N - 1) N`,
     and exposes a hitting prime wave on `N`'s strand.

4. **The 3-Tier Complexity Ladder (`FastClassicalFactoring`, `fastFactoring_implies_polyTimePrimality`)**:
   - Formalizes `FastClassicalFactoring : Prop` (open classically; solved quantumly by Shor) and
     proves that fast factoring immediately yields a polynomial-time primality test (showing
     naming hitting waves is at least as hard as detecting whether any wave hits).
-/

namespace Primorial

/-! ## Part 1: Hitting Waves = Prime Factors -/

/-- The set of prime exclusion waves hitting stone `(r, j)` on a wheel of modulus `M`. -/
def hittingWaves (M r j : ℕ) : Set ℕ :=
  {q | q.Prime ∧ M.Coprime q ∧ affineCollision M r q j}

/-- **Wave-Factor Duality**: on any active strand (`r.Coprime M`) with nonzero stone
`N = r + M * j`, the prime waves hitting `(r, j)` are *literally* the prime factors of `N`. -/
theorem mem_hittingWaves_iff_mem_primeFactors {M r j q : ℕ}
    (hr : r.Coprime M) (hN : r + M * j ≠ 0) :
    q ∈ hittingWaves M r j ↔ q ∈ (r + M * j).primeFactors := by
  rw [Nat.mem_primeFactors]
  simp only [hittingWaves, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hq, hMq, hcol⟩
    exact ⟨hq, (dvd_iff_affineCollision hMq).mpr hcol, hN⟩
  · rintro ⟨hq, hqN, _⟩
    have hMq : M.Coprime q := coprime_of_dvd_strand hr hqN
    exact ⟨hq, hMq, (dvd_iff_affineCollision hMq).mp hqN⟩

/-- **Stone Primality via Waves**: an active stone `N = r + M * j ≥ 2` is prime if and only if
the *only* prime wave hitting it is `N` itself (no smaller wave hits it). -/
theorem hittingWaves_eq_singleton_iff_prime {M r j : ℕ}
    (hr : r.Coprime M) (hN : 2 ≤ r + M * j) :
    (r + M * j).Prime ↔ hittingWaves M r j = {r + M * j} := by
  have hN0 : r + M * j ≠ 0 := by omega
  constructor
  · intro hp
    ext q
    rw [mem_hittingWaves_iff_mem_primeFactors hr hN0, Set.mem_singleton_iff,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqdvd, _⟩
      exact ((Nat.dvd_prime hp).mp hqdvd).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨hp, dvd_rfl, hN0⟩
  · intro heq
    have hminP : (r + M * j).minFac.Prime := Nat.minFac_prime (by omega)
    have hminMem : (r + M * j).minFac ∈ hittingWaves M r j := by
      rw [mem_hittingWaves_iff_mem_primeFactors hr hN0, Nat.mem_primeFactors]
      exact ⟨hminP, Nat.minFac_dvd _, hN0⟩
    rw [heq, Set.mem_singleton_iff] at hminMem
    rwa [← hminMem]

/-- Any hitting wave `q < N` splits the composite stone `N = r + M * j` into nontrivial factors. -/
theorem hittingWave_splits_stone {M r j q : ℕ}
    (hr : r.Coprime M) (hN : 2 ≤ r + M * j)
    (hq : q ∈ hittingWaves M r j) (hql : q < r + M * j) :
    1 < q ∧ q < r + M * j ∧ q ∣ r + M * j := by
  have hmem := (mem_hittingWaves_iff_mem_primeFactors hr (by omega)).mp hq
  rw [Nat.mem_primeFactors] at hmem
  exact ⟨hmem.1.one_lt, hql, hmem.2.1⟩

/-- Every composite active stone `N ≥ 2` is hit by some prime wave `q ≤ √N` (hence `q < N`). -/
theorem exists_small_hittingWave_of_composite {M r j : ℕ}
    (hr : r.Coprime M) (hN : 2 ≤ r + M * j) (hcomp : ¬(r + M * j).Prime) :
    ∃ q ∈ hittingWaves M r j, q * q ≤ r + M * j ∧ q < r + M * j := by
  have hnotvis : ¬MaskVisible (r + M * j) := fun hv => hcomp (maskVisible_iff_prime.mp hv)
  obtain ⟨q, hq, hqq, hMq, hcol⟩ :=
    (not_maskVisible_iff_exists_affineCollision hr hN).mp hnotvis
  have hqlt : q < r + M * j := by
    have := hq.two_le
    nlinarith
  exact ⟨q, ⟨hq, hMq, hcol⟩, hqq, hqlt⟩

/-! ## Part 2: The Square-Root Split Engine (Quadratic Sieve / GNFS / Shor core) -/

/-- **Square-Root Split Theorem**: if `y ≤ x`, `x^2 ≡ y^2 [MOD N]`, `N ∤ (x - y)`, and
`N ∤ (x + y)`, then `Nat.gcd (x - y) N` is a strictly nontrivial factor of `N`. -/
theorem sq_modEq_split {N x y : ℕ} (hN : 2 ≤ N) (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD N])
    (hsub : ¬N ∣ x - y) (hadd : ¬N ∣ x + y) :
    1 < Nat.gcd (x - y) N ∧ Nat.gcd (x - y) N < N ∧ Nat.gcd (x - y) N ∣ N := by
  have hdvd : Nat.gcd (x - y) N ∣ N := Nat.gcd_dvd_right (x - y) N
  have hle : Nat.gcd (x - y) N ≤ N := Nat.gcd_le_right (x - y) (by omega)
  have hlt : Nat.gcd (x - y) N < N := by
    by_contra hge
    have heq : Nat.gcd (x - y) N = N := by omega
    apply hsub
    rw [← heq]
    exact Nat.gcd_dvd_left (x - y) N
  have hgt : 1 < Nat.gcd (x - y) N := by
    by_contra hle1
    have hpos : 0 < Nat.gcd (x - y) N := Nat.gcd_pos_of_pos_right (x - y) (by omega)
    have hcop : N.Coprime (x - y) := by
      rw [Nat.Coprime, Nat.gcd_comm]
      omega
    -- `N ∣ x^2 - y^2 = (x - y) * (x + y)`, so coprimality forces `N ∣ x + y`.
    have hy2x2 : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hyx 2
    have hN_dvd_diff : N ∣ x ^ 2 - y ^ 2 := (Nat.modEq_iff_dvd' hy2x2).mp hsq.symm
    have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
      zify [hyx, hy2x2]
      ring
    rw [hfac] at hN_dvd_diff
    exact hadd (hcop.dvd_of_dvd_mul_left hN_dvd_diff)
  exact ⟨hgt, hlt, hdvd⟩

/-- Applying the Square-Root Split Theorem to an active Wheel stone directly names a
strictly smaller prime wave hitting that stone. -/
theorem sq_modEq_names_hittingWave {M r j x y : ℕ}
    (hr : r.Coprime M) (hN : 2 ≤ r + M * j) (hyx : y ≤ x)
    (hsq : x ^ 2 ≡ y ^ 2 [MOD r + M * j])
    (hsub : ¬(r + M * j) ∣ x - y) (hadd : ¬(r + M * j) ∣ x + y) :
    let q := (Nat.gcd (x - y) (r + M * j)).minFac
    q ∈ hittingWaves M r j ∧ q < r + M * j := by
  have ⟨hgt, hlt, hdvd⟩ := sq_modEq_split hN hyx hsq hsub hadd
  set d := Nat.gcd (x - y) (r + M * j)
  have hqP : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : d.minFac ∣ r + M * j := (Nat.minFac_dvd d).trans hdvd
  have hqlt : d.minFac < r + M * j := lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt
  refine ⟨?_, hqlt⟩
  rw [mem_hittingWaves_iff_mem_primeFactors hr (by omega), Nat.mem_primeFactors]
  exact ⟨hqP, hqN, by omega⟩

/-! ## Part 3: Shor's Classical Reduction (Multiplicative Period → Naming a Wave) -/

/-- Computable Shor classical post-processing: given base `a`, half-period `k`, and modulus `N`,
computes `Nat.gcd (modPow a k N - 1) N` in `O(log k + log N)` operations. -/
def shorSplit (a k N : ℕ) : ℕ :=
  Nat.gcd (modPow a k N - 1) N

/-- **Shor's Period-to-Factor Reduction**: if `u = modPow a k N` satisfies
`u^2 ≡ 1 [MOD N]` (so `2 * k` is a multiple of the multiplicative order of `a` mod `N`),
`u ≠ 1`, and `u ≠ N - 1`, then `shorSplit a k N` is a strictly nontrivial factor of `N`. -/
theorem shor_period_split {a k N : ℕ} (hN : 2 ≤ N)
    (hsq : (modPow a k N * modPow a k N) % N = 1)
    (hne1 : modPow a k N ≠ 1)
    (hneneg1 : modPow a k N ≠ N - 1) :
    1 < shorSplit a k N ∧ shorSplit a k N < N ∧ shorSplit a k N ∣ N := by
  set u := modPow a k N with hu_def
  have hu_lt : u < N := by
    rw [hu_def, modPow_eq]
    exact Nat.mod_lt _ (by omega)
  have hu_pos : 1 ≤ u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this] at hsq
    simp at hsq
  have hmodEq : u ^ 2 ≡ 1 ^ 2 [MOD N] := by
    change u ^ 2 % N = 1 ^ 2 % N
    rw [sq, hsq, one_pow, Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hsub : ¬N ∣ u - 1 := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hadd : ¬N ∣ u + 1 := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  exact sq_modEq_split hN hu_pos hmodEq hsub hadd

/-- On an active Wheel stone `N = r + M * j`, Shor's post-processing directly names a
strictly smaller prime wave hitting that stone. -/
theorem shor_period_names_hittingWave {M r j a k : ℕ}
    (hr : r.Coprime M) (hN : 2 ≤ r + M * j)
    (hsq : (modPow a k (r + M * j) * modPow a k (r + M * j)) % (r + M * j) = 1)
    (hne1 : modPow a k (r + M * j) ≠ 1)
    (hneneg1 : modPow a k (r + M * j) ≠ r + M * j - 1) :
    let q := (shorSplit a k (r + M * j)).minFac
    q ∈ hittingWaves M r j ∧ q < r + M * j := by
  have ⟨hgt, hlt, hdvd⟩ := shor_period_split hN hsq hne1 hneneg1
  set d := shorSplit a k (r + M * j)
  have hqP : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hqN : d.minFac ∣ r + M * j := (Nat.minFac_dvd d).trans hdvd
  have hqlt : d.minFac < r + M * j := lt_of_le_of_lt (Nat.minFac_le (by omega)) hlt
  refine ⟨?_, hqlt⟩
  rw [mem_hittingWaves_iff_mem_primeFactors hr (by omega), Nat.mem_primeFactors]
  exact ⟨hqP, hqN, by omega⟩

/-! ## Part 4: The 3-Tier Complexity Ladder (`FastClassicalFactoring`) -/

/-- A deterministic, cost-tracked integer factoring (splitting) algorithm:
for every composite `N ≥ 2`, `split N` returns a strictly nontrivial divisor of `N`. -/
structure DeterministicFactoringAlg where
  split : ℕ → ℕ
  cost : ℕ → ℕ
  cost_mono : Monotone cost
  spec : ∀ N : ℕ, 2 ≤ N → ¬N.Prime → 1 < split N ∧ split N < N ∧ split N ∣ N

/-- **Open Conjecture (Fast Classical Factoring)**: a deterministic algorithm splitting
every composite `N ≥ 2` in time polynomial in `log₂ N`.
Widely believed false classically (RSA depends on it); solved quantumly by Shor's algorithm. -/
def FastClassicalFactoring : Prop :=
  ∃ F : DeterministicFactoringAlg, IsPolyLogCost F.cost

/-- **Hardness Hierarchy (Naming Waves ≥ Detecting Waves)**:
a polynomial-time factoring algorithm immediately yields a polynomial-time primality test. -/
theorem fastFactoring_implies_polyTimePrimality :
    FastClassicalFactoring → Nonempty DeterministicPrimalityTest := by
  rintro ⟨F, C, k, hcost⟩
  refine ⟨{
    isPrime := fun m =>
      if m < 2 then false
      else !(decide (1 < F.split m ∧ F.split m < m ∧ F.split m ∣ m))
    cost := F.cost
    cost_mono := F.cost_mono
    spec := fun m => by
      by_cases hm2 : m < 2
      · simp only [hm2, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hp
        have := hp.two_le
        omega
      · simp only [hm2, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · intro hno
          by_contra hcomp
          exact hno (F.spec m (by omega) hcomp)
        · intro hp ⟨h1, hlt, hdvd⟩
          rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    polylog := ⟨C, k, hcost⟩
  }⟩

/-! ## Verified concrete examples -/

/-- Classic Shor example: `a = 7`, half-period `2` splits `15` into `3` (`3 ∣ 15`). -/
example : shorSplit 7 2 15 = 3 ∧ 1 < shorSplit 7 2 15 ∧ shorSplit 7 2 15 < 15 ∧
    shorSplit 7 2 15 ∣ 15 := by
  refine ⟨by decide, shor_period_split (a := 7) (k := 2) (N := 15)
    (by decide) (by decide) (by decide) (by decide)⟩

/-- Doc 1's Wheel-30 stone `77 = 17 + 30 * 2`: Shor's period split with `a = 2`, half-period `15`
recovers the exact hitting wave `q = 7 ∈ hittingWaves 30 17 2`! -/
example : shorSplit 2 15 77 = 7 ∧ (7 : ℕ) ∈ hittingWaves 30 17 2 := by
  have hval : shorSplit 2 15 77 = 7 := by decide
  have hwave := shor_period_names_hittingWave (M := 30) (r := 17) (j := 2) (a := 2) (k := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmin : (shorSplit 2 15 77).minFac = 7 := by
    rw [hval]
    exact Nat.Prime.minFac_eq (by norm_num)
  have h1 := hwave.1
  rw [show 17 + 30 * 2 = 77 by decide, hmin] at h1
  exact ⟨hval, h1⟩

/-- Splitting the Wheel-30 stone `899 = 29 + 30 * 29 = 29 * 31` via `30^2 ≡ 1 [MOD 899]`. -/
example : shorSplit 30 1 899 = 29 ∧ 29 ∈ hittingWaves 30 29 29 := by
  have hval : shorSplit 30 1 899 = 29 := by decide
  have hwave := shor_period_names_hittingWave (M := 30) (r := 29) (j := 29) (a := 30) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmin : (shorSplit 30 1 899).minFac = 29 := by
    rw [hval]
    exact Nat.Prime.minFac_eq (by norm_num)
  have h1 := hwave.1
  rw [show 29 + 30 * 29 = 899 by decide, hmin] at h1
  exact ⟨hval, h1⟩

end Primorial
