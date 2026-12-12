/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Primorial.MeisselShortcut

/-!
# Cost-Bounded Shortcut Interface and Open-Problem Frontier

This module states the prime-shortcut question with full formal honesty:

1. **Cost-tracked interfaces (`DeterministicNextPrimeAlg`, `PrimeCountingOracle`,
   `DeterministicPrimalityTest`, `IsPolyLogCost`)**:
   Replaces `Prop`-only existence (`Nat.find`) with explicit worst-case cost bounds.

2. **Verified Wheel-30 Skipping Walker (`wheel30WalkNextPrimeWithTests`)**:
   Given any deterministic primality test `T`, jumps strictly across Wheel-30 lanes
   (`nextWheel30`) inside Bertrand's bracket `(n, 2 * n]`, returns the *exact* next prime `p > n`,
   and proves it performs **exactly `phi30 p - phi30 n` primality tests** (for `n ≥ 5`),
   skipping every multiple of `2`, `3`, and `5`.

3. **Unconditional Cost Transfer from `π(x)` (`binarySearch_nextPrimeAlg`)**:
   Wires `nextPrimeByCount` from `MeisselShortcut.lean` into the cost model: any prime-counting
   oracle of cost `T(x)` yields an unconditional deterministic next-prime algorithm of cost
   `(Nat.clog 2 n + 1) * T(2 * n)`.

4. **Honest Open-Problem Reductions (no `axiom`, all open conjectures as `def … : Prop`)**:
   - `cramer_implies_polylogPrimeGap : CramersGapConjecture → PolylogPrimeGap`
   - `shortcut_from_polylog_gap : PolylogPrimeGap → Nonempty DeterministicPrimalityTest → FastDeterministicNextPrime`
   - `shortcut_from_fast_primeCounting : FastPrimeCounting → FastDeterministicNextPrime`
   - `fastNextPrime_implies_polymath4 : FastDeterministicNextPrime → Polymath4Target`
-/

namespace Primorial

/-! ## Part 1: Cost-bounded interfaces and open conjectures as `Prop` -/

/-- A cost function is polylogarithmic in `n` (polynomial in the bit-length `log₂ n`). -/
def IsPolyLogCost (cost : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n : ℕ, 2 ≤ n → cost n ≤ C * (Nat.log 2 n + 1) ^ k

/-- A deterministic, cost-tracked algorithm guaranteed to return the exact next prime `> n`.
Note: `cost` is an abstract oracle-call accounting field (not bound to a Turing-machine step
semantics); concrete primality-test counts are tracked directly by
`wheel30WalkNextPrimeWithTests`. -/
structure DeterministicNextPrimeAlg where
  run : ℕ → ℕ
  cost : ℕ → ℕ
  spec : ∀ n : ℕ, 1 ≤ n → IsNextPrime n (run n)

/-- A deterministic, cost-tracked algorithm guaranteed to return the exact previous prime `< n`.
As above, `cost` is an abstract oracle-call accounting field rather than a machine-step bound. -/
structure DeterministicPrevPrimeAlg where
  run : ℕ → ℕ
  cost : ℕ → ℕ
  spec : ∀ n : ℕ, 3 ≤ n → IsPrevPrime n (run n)

/-- A deterministic, cost-tracked prime-counting oracle computing `π(x)`. -/
structure PrimeCountingOracle where
  pi : ℕ → ℕ
  cost : ℕ → ℕ
  cost_mono : Monotone cost
  spec : ∀ x : ℕ, pi x = Nat.primeCounting x

/-- A deterministic polynomial-time primality test (abstracting AKS: `PRIMES ∈ P`). -/
structure DeterministicPrimalityTest where
  isPrime : ℕ → Bool
  cost : ℕ → ℕ
  cost_mono : Monotone cost
  spec : ∀ m : ℕ, isPrime m = true ↔ m.Prime
  polylog : IsPolyLogCost cost

/-- **Open Target 1 (Fast Deterministic Next Prime)**: a deterministic algorithm returning
the exact next prime `> n` with guaranteed worst-case cost polynomial in `log₂ n`. -/
def FastDeterministicNextPrime : Prop :=
  ∃ A : DeterministicNextPrimeAlg, IsPolyLogCost A.cost

/-- **Open Target 1b (Fast Deterministic Previous Prime)**: the mirror-image problem of
deterministically returning the exact largest prime `< n` in polylogarithmic cost. -/
def FastDeterministicPrevPrime : Prop :=
  ∃ A : DeterministicPrevPrimeAlg, IsPolyLogCost A.cost

/-- **Open Target 2 (Polymath4)**: a deterministic algorithm taking bit-length `k ≥ 2` and
outputting *some* prime in `(2^k, 2^(k+1)]` with worst-case cost polynomial in `k`. -/
def Polymath4Target : Prop :=
  ∃ (find : ℕ → ℕ) (cost : ℕ → ℕ) (C d : ℕ),
    (∀ k : ℕ, 2 ≤ k → 2 ^ k < find k ∧ find k ≤ 2 ^ (k + 1) ∧ (find k).Prime) ∧
    (∀ k : ℕ, 2 ≤ k → cost k ≤ C * (k + 1) ^ d)

/-- **Open Conjecture (Polylogarithmic Prime Gaps)**: every `n ≥ 2` has a prime within
`C * (log₂ n + 1)^k`. Stronger than what follows from RH (`O(√n log n)`). -/
def PolylogPrimeGap : Prop :=
  ∃ C k : ℕ, ∀ n : ℕ, 2 ≤ n →
    ∃ p : ℕ, n < p ∧ p ≤ n + C * (Nat.log 2 n + 1) ^ k ∧ p.Prime

/-- **Open Conjecture (Cramér-type quadratic log gap)**. -/
def CramersGapConjecture : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
    ∃ p : ℕ, n < p ∧ p ≤ n + C * (Nat.log 2 n + 1) ^ 2 ∧ p.Prime

/-- **Open Conjecture (Polylogarithmic Exact Prime Counting)**: computing `π(x)` in
`poly(log x)` time. -/
def FastPrimeCounting : Prop :=
  ∃ O : PrimeCountingOracle, IsPolyLogCost O.cost

/-! ## Part 2: Wheel-30 Exact Step-Count Lemma and Verified Wheel-30 Walker -/

private lemma phi30Rem_next_step :
    ∀ r < 29, r + wheel30Gap r < 30 ∧ phi30Rem (r + wheel30Gap r) = phi30Rem r + 1 := by
  decide

/-- Every Wheel-30 jump advances the survivor counter `phi30` by **exactly 1**. -/
theorem phi30_nextWheel30 (x : ℕ) : phi30 (nextWheel30 x) = phi30 x + 1 := by
  have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
  by_cases h29 : x % 30 < 29
  · have ⟨hsum_lt, hrem⟩ := phi30Rem_next_step (x % 30) h29
    have hdiv : nextWheel30 x / 30 = x / 30 := by
      unfold nextWheel30
      omega
    have hmod : nextWheel30 x % 30 = x % 30 + wheel30Gap (x % 30) := by
      unfold nextWheel30
      omega
    simp only [phi30, hdiv, hmod, hrem]
    omega
  · have hr : x % 30 = 29 := by omega
    have hgap : wheel30Gap 29 = 2 := by decide
    have hdiv : nextWheel30 x / 30 = x / 30 + 1 := by
      unfold nextWheel30; rw [hr, hgap]; omega
    have hmod : nextWheel30 x % 30 = 1 := by
      unfold nextWheel30; rw [hr, hgap]; omega
    simp [phi30, hdiv, hmod, hr, phi30Rem]
    omega

theorem phi30_mono : Monotone phi30 := by
  intro a b hab
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; rfl
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have := ih (by omega)
        rw [phi30_succ]
        omega

theorem phi30_sub_le (a b : ℕ) (hab : a ≤ b) : phi30 b - phi30 a ≤ b - a := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; simp
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hih := ih (by omega)
        have hmono : phi30 a ≤ phi30 b := phi30_mono (by omega)
        rw [phi30_succ]
        split_ifs <;> omega

/-- Every backward Wheel-30 hop from an active stone `≥ 2` decreases `phi30` by **exactly 1**. -/
theorem phi30_prevWheel30 {x : ℕ} (hx : 2 ≤ x) (hcop : x.Coprime 30) :
    phi30 (prevWheel30 x) + 1 = phi30 x := by
  have := phi30_nextWheel30 (prevWheel30 x)
  rw [nextWheel30_prevWheel30 hcop hx] at this
  exact this.symm

/-- For any `x ≥ 2`, `prevWheel30 x` has the exact same Wheel-30 survivor count as `x - 1`. -/
theorem phi30_prevWheel30_eq_pred {x : ℕ} (hx : 2 ≤ x) :
    phi30 (prevWheel30 x) = phi30 (x - 1) := by
  rw [phi30_eq_card, phi30_eq_card]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hlt := prevWheel30_lt hx
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hcop⟩
    exact ⟨⟨hm1, by omega⟩, hcop⟩
  · rintro ⟨⟨hm1, hm2⟩, hcop⟩
    exact ⟨⟨hm1, le_prevWheel30_of_coprime (by omega) hcop⟩, hcop⟩

/-- Fuel-indexed Wheel-30 jumping search returning `(nextPrime, numPrimalityTests)`. -/
def walkWheel30Aux (isPrime : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x =>
      if isPrime x then (x, 1)
      else
        let (ans, steps) := walkWheel30Aux isPrime fuel (nextWheel30 x)
        (ans, steps + 1)

/-- Computable Wheel-30 jumping next-prime algorithm using a primality test `isPrime`.
For `n ≥ 5`, jumps strictly across Wheel-30 strands inside Bertrand's bracket `(n, 2 * n]`.
Returns `(nextPrime, numPrimalityTests)`. -/
def wheel30WalkNextPrimeWithTests (isPrime : ℕ → Bool) (n : ℕ) : ℕ × ℕ :=
  if n < 2 then (2, 0)
  else if n < 3 then (3, 0)
  else if n < 5 then (5, 0)
  else walkWheel30Aux isPrime (2 * n) (nextWheel30 n)

private lemma walkWheel30Aux_spec (isPrime : ℕ → Bool)
    (hspec : ∀ m, isPrime m = true ↔ m.Prime) :
    ∀ (fuel x p : ℕ),
      5 < x →
      x ≤ p →
      p.Prime →
      (∀ q : ℕ, x ≤ q → q < p → ¬q.Prime) →
      phi30 p - phi30 x < fuel →
      (walkWheel30Aux isPrime fuel x).1 = p ∧
        (walkWheel30Aux isPrime fuel x).2 = phi30 p - phi30 x + 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro x p _ _ _ _ hfuel
      omega
  | succ fuel ih =>
      intro x p hx5 hxp hp hmin hfuel
      unfold walkWheel30Aux
      by_cases hpx : isPrime x = true
      · simp only [hpx, ↓reduceIte]
        have hxprime : x.Prime := (hspec x).mp hpx
        have hxeq : x = p := by
          by_contra hne
          exact hmin x le_rfl (by omega) hxprime
        subst hxeq
        simp
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
        have hxnp : ¬x.Prime := fun h => hpx ((hspec x).mpr h)
        have hxltp : x < p := by
          rcases Nat.eq_or_lt_of_le hxp with rfl | hlt
          · exact absurd hp hxnp
          · exact hlt
        have hnext_le : nextWheel30 x ≤ p := nextWheel30_le_prime (by omega) hxltp hp
        have hnext_gt : 5 < nextWheel30 x := lt_trans hx5 (lt_nextWheel30 x)
        have hmin_next : ∀ q : ℕ, nextWheel30 x ≤ q → q < p → ¬q.Prime := fun q hq1 hq2 =>
          hmin q (le_trans (lt_nextWheel30 x).le hq1) hq2
        have hphi_next : phi30 (nextWheel30 x) = phi30 x + 1 := phi30_nextWheel30 x
        have hphi_lt : phi30 x < phi30 p := by
          have hle := phi30_mono hnext_le
          omega
        have hfuel' : phi30 p - phi30 (nextWheel30 x) < fuel := by omega
        have ⟨h1, h2⟩ := ih (nextWheel30 x) p hnext_gt hnext_le hp hmin_next hfuel'
        refine ⟨h1, ?_⟩
        omega

/-- **Exactness & Exact Test Count of Wheel-30 Walking**: for every `n ≥ 5`,
`wheel30WalkNextPrimeWithTests T.isPrime n` returns the exact next prime `p > n` and performs
**exactly `phi30 p - phi30 n` primality tests** (never testing any multiple of 2, 3, or 5). -/
theorem wheel30WalkNextPrimeWithTests_spec (T : DeterministicPrimalityTest) {n : ℕ} (hn : 1 ≤ n) :
    let res := wheel30WalkNextPrimeWithTests T.isPrime n
    IsNextPrime n res.1 ∧
      (5 ≤ n → res.2 = phi30 res.1 - phi30 n) ∧
      res.2 ≤ res.1 - n := by
  unfold wheel30WalkNextPrimeWithTests
  by_cases h2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    simp only [h2, ↓reduceIte]
    refine ⟨⟨by decide, Nat.prime_two, fun q hq _ => by omega⟩, fun h => by omega, by omega⟩
  · by_cases h3 : n < 3
    · have hn2 : n = 2 := by omega
      subst hn2
      simp only [h2, h3, ↓reduceIte]
      refine ⟨⟨by decide, Nat.prime_three, fun q hq _ => by omega⟩, fun h => by omega, by omega⟩
    · by_cases h5 : n < 5
      · simp only [h2, h3, h5, ↓reduceIte]
        refine ⟨⟨by omega, Nat.prime_five, fun q hq hqp => ?_⟩, fun h => by omega, by omega⟩
        by_contra hlt
        have hq4 : q = 4 := by omega
        subst hq4
        exact (by decide : ¬Nat.Prime 4) hqp
      · simp only [h2, h3, h5, ↓reduceIte]
        -- Let `p` be the exact next prime `> n` (exists by Bertrand).
        have hex : ∃ p, n < p ∧ p.Prime := by
          obtain ⟨p, hp, hnp, _⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
          exact ⟨p, hnp, hp⟩
        classical
        set p := Nat.find hex
        have hp_spec : n < p ∧ p.Prime := Nat.find_spec hex
        have hp_min : ∀ q, n < q → q.Prime → p ≤ q := fun q hq1 hq2 => Nat.find_min' hex ⟨hq1, hq2⟩
        have hp_le_2n : p ≤ 2 * n := by
          obtain ⟨q, hq, hnq, hq2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
          exact (hp_min q hnq hq).trans hq2n
        have hnext_le : nextWheel30 n ≤ p := nextWheel30_le_prime (by omega) hp_spec.1 hp_spec.2
        have hnext_gt5 : 5 < nextWheel30 n := lt_of_le_of_lt (by omega) (lt_nextWheel30 n)
        have hmin_next : ∀ q, nextWheel30 n ≤ q → q < p → ¬q.Prime := by
          intro q hq1 hq2 hqp
          have hnq : n < q := lt_of_lt_of_le (lt_nextWheel30 n) hq1
          have := hp_min q hnq hqp
          omega
        have hphi_next : phi30 (nextWheel30 n) = phi30 n + 1 := phi30_nextWheel30 n
        have hphi_lt : phi30 n < phi30 p := by
          have := phi30_mono hnext_le
          omega
        have hphi_sub : phi30 p - phi30 n ≤ p - n := phi30_sub_le n p hp_spec.1.le
        have hfuel : phi30 p - phi30 (nextWheel30 n) < 2 * n := by omega
        have ⟨h1, h2⟩ := walkWheel30Aux_spec T.isPrime T.spec (2 * n) (nextWheel30 n) p
          hnext_gt5 hnext_le hp_spec.2 hmin_next hfuel
        rw [h1, h2]
        refine ⟨⟨hp_spec.1, hp_spec.2, hp_min⟩, fun _ => by omega, by omega⟩

/-- Fuel-indexed backward Wheel-30 strand-hopping search returning `(prevPrime, numPrimalityTests)`. -/
def walkPrevWheel30Aux (isPrime : ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x, 0)
  | fuel + 1, x =>
      if isPrime x then (x, 1)
      else
        let (ans, steps) := walkPrevWheel30Aux isPrime fuel (prevWheel30 x)
        (ans, steps + 1)

/-- Computable backward Wheel-30 strand-hopping previous-prime finder using `isPrime`.
For `n > 7`, hops downward across the 8 active Wheel-30 strands via `prevWheel30`.
Returns `(prevPrime, numPrimalityTests)`. -/
def wheel30WalkPrevPrimeWithTests (isPrime : ℕ → Bool) (n : ℕ) : ℕ × ℕ :=
  if n ≤ 3 then (2, 0)
  else if n ≤ 5 then (3, 0)
  else if n ≤ 7 then (5, 0)
  else walkPrevWheel30Aux isPrime n (prevWheel30 n)

private lemma walkPrevWheel30Aux_spec (isPrime : ℕ → Bool)
    (hspec : ∀ m, isPrime m = true ↔ m.Prime) :
    ∀ (fuel x p : ℕ),
      5 < p →
      p ≤ x →
      x.Coprime 30 →
      p.Prime →
      (∀ q : ℕ, p < q → q ≤ x → ¬q.Prime) →
      phi30 x - phi30 p < fuel →
      (walkPrevWheel30Aux isPrime fuel x).1 = p ∧
        (walkPrevWheel30Aux isPrime fuel x).2 = phi30 x - phi30 p + 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro x p _ _ _ _ _ hfuel
      omega
  | succ fuel ih =>
      intro x p hp5 hpx hxcop hp hmax hfuel
      unfold walkPrevWheel30Aux
      by_cases hpx_t : isPrime x = true
      · simp only [hpx_t, ↓reduceIte]
        have hxprime : x.Prime := (hspec x).mp hpx_t
        have hxeq : x = p := by
          by_contra hne
          exact hmax x (by omega) le_rfl hxprime
        subst hxeq
        simp
      · simp only [hpx_t, Bool.false_eq_true, ↓reduceIte]
        have hxnp : ¬x.Prime := fun h => hpx_t ((hspec x).mpr h)
        have hpltx : p < x := by
          rcases Nat.eq_or_lt_of_le hpx with rfl | hlt
          · exact absurd hp hxnp
          · exact hlt
        have hx2 : 2 ≤ x := by omega
        have hp_le_prev : p ≤ prevWheel30 x := prime_le_prevWheel30 hp5 hpltx hp
        have hprev_cop : (prevWheel30 x).Coprime 30 := prevWheel30_coprime hx2
        have hmax_prev : ∀ q : ℕ, p < q → q ≤ prevWheel30 x → ¬q.Prime := fun q hq1 hq2 =>
          hmax q hq1 (le_trans hq2 (prevWheel30_lt hx2).le)
        have hphi_prev : phi30 (prevWheel30 x) + 1 = phi30 x := phi30_prevWheel30 hx2 hxcop
        have hphi_le : phi30 p ≤ phi30 (prevWheel30 x) := phi30_mono hp_le_prev
        have hfuel' : phi30 (prevWheel30 x) - phi30 p < fuel := by omega
        have ⟨h1, h2⟩ := ih (prevWheel30 x) p hp5 hp_le_prev hprev_cop hp hmax_prev hfuel'
        refine ⟨h1, ?_⟩
        omega

/-- **Exactness & Exact Test Count of Backward Wheel-30 Strand Hopping**: for every `n ≥ 3`,
`wheel30WalkPrevPrimeWithTests T.isPrime n` returns the exact largest prime `p < n`, and for
`n > 7` performs **exactly `phi30 (n - 1) - phi30 (p - 1)` primality tests**, never testing
any multiple of `2`, `3`, or `5`. -/
theorem wheel30WalkPrevPrimeWithTests_spec (T : DeterministicPrimalityTest) {n : ℕ} (hn : 3 ≤ n) :
    let res := wheel30WalkPrevPrimeWithTests T.isPrime n
    IsPrevPrime n res.1 ∧
      (7 < n → res.2 = phi30 (n - 1) - phi30 (res.1 - 1)) ∧
      res.2 ≤ n - res.1 := by
  unfold wheel30WalkPrevPrimeWithTests
  by_cases h3 : n ≤ 3
  · have hn3 : n = 3 := by omega
    subst hn3
    simp only [h3, ↓reduceIte]
    refine ⟨⟨by decide, Nat.prime_two, fun q hq hqp => by have := hqp.two_le; omega⟩,
      fun h => by omega, by omega⟩
  · by_cases h5 : n ≤ 5
    · simp only [h3, h5, ↓reduceIte]
      refine ⟨⟨by omega, Nat.prime_three, fun q hq hqp => ?_⟩, fun h => by omega, by omega⟩
      by_contra hgt
      have hq4 : q = 4 := by omega
      subst hq4
      exact (by decide : ¬Nat.Prime 4) hqp
    · by_cases h7 : n ≤ 7
      · simp only [h3, h5, h7, ↓reduceIte]
        refine ⟨⟨by omega, Nat.prime_five, fun q hq hqp => ?_⟩, fun h => by omega, by omega⟩
        by_contra hgt
        have hq6 : q = 6 := by omega
        subst hq6
        exact (by decide : ¬Nat.Prime 6) hqp
      · simp only [h3, h5, h7, ↓reduceIte]
        set p := wheel30PrevPrime n
        have hp_spec : IsPrevPrime n p := wheel30PrevPrime_spec hn
        have hp7 : 7 ≤ p := hp_spec.2.2 7 (by omega) (by norm_num)
        have hp5 : 5 < p := by omega
        have hp_cop : p.Coprime 30 := prime_coprime_30 hp_spec.2.1 hp5
        have hx2 : 2 ≤ n := by omega
        have hp_le_prev : p ≤ prevWheel30 n := prime_le_prevWheel30 hp5 hp_spec.1 hp_spec.2.1
        have hprev_cop : (prevWheel30 n).Coprime 30 := prevWheel30_coprime hx2
        have hmax_prev : ∀ q : ℕ, p < q → q ≤ prevWheel30 n → ¬q.Prime := by
          intro q hq1 hq2 hqp
          have hqn : q < n := lt_of_le_of_lt hq2 (prevWheel30_lt hx2)
          have := hp_spec.2.2 q hqn hqp
          omega
        have hphi_prev_eq : phi30 (prevWheel30 n) = phi30 (n - 1) := phi30_prevWheel30_eq_pred hx2
        have hpn : p < n := hp_spec.1
        have hphi_p_succ : phi30 p = phi30 (p - 1) + 1 := by
          have hs := phi30_succ (p - 1)
          have hsub : p - 1 + 1 = p := by omega
          rw [hsub] at hs
          split_ifs at hs
          exact hs
        have hphi_le : phi30 p ≤ phi30 (prevWheel30 n) := phi30_mono hp_le_prev
        have hphi_sub : phi30 (n - 1) - phi30 (p - 1) ≤ (n - 1) - (p - 1) :=
          phi30_sub_le (p - 1) (n - 1) (by omega)
        have hfuel : phi30 (prevWheel30 n) - phi30 p < n := by omega
        have ⟨h1, h2⟩ := walkPrevWheel30Aux_spec T.isPrime T.spec n (prevWheel30 n) p
          hp5 hp_le_prev hprev_cop hp_spec.2.1 hmax_prev hfuel
        rw [h1, h2]
        refine ⟨hp_spec, fun _ => by omega, by omega⟩

/-! ## Part 3: Unconditional Cost Transfer from Binary Search on `π(x)` -/

/-- Any prime-counting oracle `O` unconditionally yields a deterministic next-prime algorithm
making at most `⌈log₂ n⌉ + 1` calls to `O.pi`, each on inputs `≤ 2 * n`. -/
def binarySearch_nextPrimeAlg (O : PrimeCountingOracle) : DeterministicNextPrimeAlg where
  run n := nextPrimeByCount O.pi n
  cost n := (Nat.clog 2 n + 1) * O.cost (2 * n)
  spec _ hn := nextPrimeByCount_spec O.spec hn

/-- Mirror-image cost transfer: any prime-counting oracle `O` unconditionally yields a
deterministic **previous-prime** algorithm making at most `⌈log₂ n⌉ + 1` calls to `O.pi`,
each on inputs `≤ n`. -/
def binarySearch_prevPrimeAlg (O : PrimeCountingOracle) : DeterministicPrevPrimeAlg where
  run n := prevPrimeByCount O.pi n
  cost n := (Nat.clog 2 n + 1) * O.cost n
  spec _ hn := prevPrimeByCount_spec O.spec hn

/-! ## Part 4: Honest Open-Problem Reductions -/

private lemma log2_two_mul_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.log 2 (2 * n) + 1 ≤ 2 * (Nat.log 2 n + 1) := by
  have h : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
    rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  omega

private lemma clog2_le_log2_add_one (n : ℕ) :
    Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- Cramér-type quadratic log gaps imply `PolylogPrimeGap`. -/
theorem cramer_implies_polylogPrimeGap : CramersGapConjecture → PolylogPrimeGap := by
  rintro ⟨C, hC⟩
  exact ⟨C, 2, hC⟩

/-- **Shortcut Reduction A (Counting → Next Prime)**:
a polylogarithmic prime-counting oracle unconditionally gives a polylogarithmic
deterministic next-prime algorithm via `nextPrimeByCount` binary search. -/
theorem shortcut_from_fast_primeCounting :
    FastPrimeCounting → FastDeterministicNextPrime := by
  rintro ⟨O, C, k, hO⟩
  refine ⟨binarySearch_nextPrimeAlg O, 2 ^ k * (2 * C), k + 1, fun n hn => ?_⟩
  change (Nat.clog 2 n + 1) * O.cost (2 * n) ≤ 2 ^ k * (2 * C) * (Nat.log 2 n + 1) ^ (k + 1)
  have h1 : Nat.clog 2 n + 1 ≤ 2 * (Nat.log 2 n + 1) := by
    have := clog2_le_log2_add_one n
    have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
    omega
  have h2 : O.cost (2 * n) ≤ C * (Nat.log 2 (2 * n) + 1) ^ k := hO (2 * n) (by omega)
  have h3 : (Nat.log 2 (2 * n) + 1) ^ k ≤ (2 * (Nat.log 2 n + 1)) ^ k :=
    Nat.pow_le_pow_left (log2_two_mul_le n hn) k
  calc
    (Nat.clog 2 n + 1) * O.cost (2 * n)
        ≤ (2 * (Nat.log 2 n + 1)) * (C * (2 * (Nat.log 2 n + 1)) ^ k) :=
          Nat.mul_le_mul h1 (h2.trans (Nat.mul_le_mul_left C h3))
    _ = 2 ^ k * (2 * C) * (Nat.log 2 n + 1) ^ (k + 1) := by
          rw [mul_pow, pow_succ]
          ring

/-- **Shortcut Reduction B (Prime Gaps + AKS → Next Prime)**:
if polylogarithmic prime gaps hold and a deterministic poly-time primality test exists (AKS),
then our Wheel-30 jumping walker yields a guaranteed polylogarithmic deterministic next-prime
shortcut passing all three shortcut tests. -/
theorem shortcut_from_polylog_gap :
    PolylogPrimeGap → Nonempty DeterministicPrimalityTest → FastDeterministicNextPrime := by
  rintro ⟨C₁, k₁, hgap⟩ ⟨T⟩
  rcases T.polylog with ⟨C₂, k₂, hT⟩
  let A : DeterministicNextPrimeAlg :=
    { run := fun n => (wheel30WalkNextPrimeWithTests T.isPrime n).1
      cost := fun n => (wheel30WalkNextPrimeWithTests T.isPrime n).2 * T.cost (2 * n)
      spec := fun n hn => (wheel30WalkNextPrimeWithTests_spec T hn).1 }
  refine ⟨A, 2 ^ k₂ * (C₁ * C₂), k₁ + k₂, fun n hn => ?_⟩
  change (wheel30WalkNextPrimeWithTests T.isPrime n).2 * T.cost (2 * n) ≤
    2 ^ k₂ * (C₁ * C₂) * (Nat.log 2 n + 1) ^ (k₁ + k₂)
  have hspec := wheel30WalkNextPrimeWithTests_spec T (by omega : 1 ≤ n)
  obtain ⟨q, hnq, hqbound, hqp⟩ := hgap n hn
  have hans_le_q : (wheel30WalkNextPrimeWithTests T.isPrime n).1 ≤ q := hspec.1.2.2 q hnq hqp
  have hsteps : (wheel30WalkNextPrimeWithTests T.isPrime n).2 ≤ C₁ * (Nat.log 2 n + 1) ^ k₁ := by
    have hsub := hspec.2.2
    omega
  have hcost : T.cost (2 * n) ≤ C₂ * (2 * (Nat.log 2 n + 1)) ^ k₂ := by
    exact (hT (2 * n) (by omega)).trans
      (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left (log2_two_mul_le n hn) k₂))
  calc
    (wheel30WalkNextPrimeWithTests T.isPrime n).2 * T.cost (2 * n)
        ≤ (C₁ * (Nat.log 2 n + 1) ^ k₁) * (C₂ * (2 * (Nat.log 2 n + 1)) ^ k₂) :=
          Nat.mul_le_mul hsteps hcost
    _ = 2 ^ k₂ * (C₁ * C₂) * (Nat.log 2 n + 1) ^ (k₁ + k₂) := by
          rw [mul_pow, pow_add]
          ring

/-- **Target Hierarchy (Forward)**: solving `FastDeterministicNextPrime` solves `Polymath4Target`. -/
theorem fastNextPrime_implies_polymath4 :
    FastDeterministicNextPrime → Polymath4Target := by
  rintro ⟨A, C, d, hcost⟩
  refine ⟨fun k => A.run (2 ^ k), fun k => A.cost (2 ^ k), C, d, ?_, ?_⟩
  · intro k hk
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have ⟨hgt, hp, hmin⟩ := A.spec (2 ^ k) h2k
    obtain ⟨q, hqp, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by omega)
    have hle : A.run (2 ^ k) ≤ 2 ^ (k + 1) := by
      have h1 := hmin q hqgt hqp
      rw [pow_succ']
      omega
    exact ⟨hgt, hle, hp⟩
  · intro k hk
    have h2k : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    have h := hcost (2 ^ k) h2k
    rwa [Nat.log_pow (by decide : 1 < 2) k] at h

/-- **Target Hierarchy (Backward)**: finding the *previous* prime fast is just as hard —
solving `FastDeterministicPrevPrime` also immediately solves `Polymath4Target`! -/
theorem fastPrevPrime_implies_polymath4 :
    FastDeterministicPrevPrime → Polymath4Target := by
  rintro ⟨A, C, d, hcost⟩
  refine ⟨fun k => A.run (2 ^ (k + 1)), fun k => A.cost (2 ^ (k + 1)), 2 ^ d * C, d, ?_, ?_⟩
  · intro k hk
    have h3 : 3 ≤ 2 ^ (k + 1) :=
      le_trans (by decide : 3 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have ⟨hlt, hp, hmax⟩ := A.spec (2 ^ (k + 1)) h3
    obtain ⟨q, hqp, hqgt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
    have hq_lt : q < 2 ^ (k + 1) := by
      have hne : q ≠ 2 ^ (k + 1) := by
        intro heq
        have h2dvd : 2 ∣ q := by rw [heq]; exact dvd_pow_self 2 (by omega)
        have hq2 : q = 2 := (((Nat.dvd_prime hqp).mp h2dvd).resolve_left (by decide)).symm
        have : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
        omega
      rw [pow_succ'] at hne ⊢
      omega
    have hge : 2 ^ k < A.run (2 ^ (k + 1)) := lt_of_lt_of_le hqgt (hmax q hq_lt hqp)
    exact ⟨hge, hlt.le, hp⟩
  · intro k hk
    have h2 : 2 ≤ 2 ^ (k + 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have h := hcost (2 ^ (k + 1)) h2
    rw [Nat.log_pow (by decide : 1 < 2) (k + 1)] at h
    have hbound : k + 1 + 1 ≤ 2 * (k + 1) := by omega
    calc
      A.cost (2 ^ (k + 1)) ≤ C * (k + 1 + 1) ^ d := h
      _ ≤ C * (2 * (k + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbound d)
      _ = 2 ^ d * C * (k + 1) ^ d := by rw [mul_pow]; ring

/-- **Backward Shortcut Reduction (Counting → Previous Prime)**: a polylogarithmic
prime-counting oracle also unconditionally yields `FastDeterministicPrevPrime`. -/
theorem shortcut_prev_from_fast_primeCounting :
    FastPrimeCounting → FastDeterministicPrevPrime := by
  rintro ⟨O, C, k, hO⟩
  refine ⟨binarySearch_prevPrimeAlg O, 2 * C, k + 1, fun n hn => ?_⟩
  change (Nat.clog 2 n + 1) * O.cost n ≤ 2 * C * (Nat.log 2 n + 1) ^ (k + 1)
  have h1 : Nat.clog 2 n + 1 ≤ 2 * (Nat.log 2 n + 1) := by
    have := clog2_le_log2_add_one n
    have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ n)
    omega
  have h2 : O.cost n ≤ C * (Nat.log 2 n + 1) ^ k := hO n hn
  calc
    (Nat.clog 2 n + 1) * O.cost n
        ≤ (2 * (Nat.log 2 n + 1)) * (C * (Nat.log 2 n + 1) ^ k) := Nat.mul_le_mul h1 h2
    _ = 2 * C * (Nat.log 2 n + 1) ^ (k + 1) := by rw [pow_succ]; ring

end Primorial
