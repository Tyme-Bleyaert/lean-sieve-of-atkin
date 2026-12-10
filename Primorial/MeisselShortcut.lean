/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Primorial.WheelJump
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases

/-!
# Binary-Search Next-Prime and Primorial-Wheel Meissel–Lehmer Shortcut

This module turns the primorial wheel into a genuine, deterministic, machine-verified shortcut
along two complementary lines:

1. **Exact Binary-Search Next-Prime (`nextPrimeByCount`)**:
   - Instead of walking integer by integer from `n`, uses Bertrand's postulate to bracket the
     exact next prime inside `(n, 2 * n]` and bisects the prime-counting function `π`.
   - Proves `nextPrimeByCount_spec` (returns the *exact* least prime `> n`) and
     `nextPrimeByCount_queries_le` (makes at most `Nat.clog 2 n + 1` calls to `π`, never
     inspecting the integers in between).
   - Transfers any sublinear `π(x)` algorithm directly to an unconditional deterministic next-prime
     algorithm (`O(n^(2/3) log n)` with Meissel–Lehmer; `O(n^(1/2+ε))` with Lagarias–Odlyzko).

2. **Primorial-Wheel Legendre & Meissel–Lehmer Identities (`wheelCount`, `legendre_identity`,
   `meissel_identity`)**:
   - Connects the `a`-th primorial wheel survivor count `φ(x, a) = wheelCount x a` directly to
     `phi30` at the base `a = 3` (`wheelCount_three_eq_phi30`).
   - Proves the recurrence `wheelCount_succ`, Legendre's `√x` identity (`legendre_identity`),
     and Meissel's cube-root identity (`meissel_identity`, requiring only primes up to `x^(1/3)`
     in `φ` plus the semiprime sum `P₂`).

3. **Executable Verified Implementation (`wheel30Pi`, `wheel30NextPrime`)**:
   - Implements a fully computable Wheel-30-anchored prime counter `wheel30Pi`, proves
     `wheel30Pi x = Nat.primeCounting x` for all `x`, and wires it into `nextPrimeByCount`.
-/

open scoped BigOperators

namespace Primorial

/-! ## Part 1: Specification and Binary-Search Next-Prime -/

/-- `p` is the exact next prime strictly greater than `n`. -/
def IsNextPrime (n p : ℕ) : Prop :=
  n < p ∧ p.Prime ∧ ∀ q : ℕ, n < q → q.Prime → p ≤ q

/-- `p` is the exact previous prime strictly less than `n`. -/
def IsPrevPrime (n p : ℕ) : Prop :=
  p < n ∧ p.Prime ∧ ∀ q : ℕ, q < n → q.Prime → q ≤ p

lemma primeCounting_lt_iff_exists_prime {a b : ℕ} (hab : a ≤ b) :
    Nat.primeCounting a < Nat.primeCounting b ↔ ∃ p : ℕ, a < p ∧ p ≤ b ∧ p.Prime := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := Nat.primesLE_mono hab
  constructor
  · intro hlt
    have hss : Nat.primesLE a ⊂ Nat.primesLE b :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨p, hpb, hpa⟩ := Finset.exists_of_ssubset hss
    rw [Nat.mem_primesLE] at hpb hpa
    have hap : a < p := by
      by_contra hle
      exact hpa ⟨by omega, hpb.2⟩
    exact ⟨p, hap, hpb.1, hpb.2⟩
  · rintro ⟨p, hap, hpb, hp⟩
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset hsub |>.mpr ⟨p, ?_, ?_⟩
    · exact Nat.mem_primesLE.mpr ⟨hpb, hp⟩
    · intro hpa
      have := (Nat.mem_primesLE.mp hpa).1
      omega

lemma primeCounting_lt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Nat.primeCounting n < Nat.primeCounting (2 * n) := by
  rw [primeCounting_lt_iff_exists_prime (by omega)]
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, hnp, hp2n, hp⟩

/-- Fuel-indexed binary search over `(lo, hi]` for the least `x` with `target < pi x`,
returning `(answer, queryCount)`. -/
def binSearchPrimeAux (pi : ℕ → ℕ) (target : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, hi => (hi, 0)
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if target < pi mid then
          let (ans, q) := binSearchPrimeAux pi target fuel lo mid
          (ans, q + 1)
        else
          let (ans, q) := binSearchPrimeAux pi target fuel mid hi
          (ans, q + 1)
      else
        (hi, 0)

/-- Computable binary-search next-prime finder given a prime-counting function `pi`.
Returns `(nextPrime, numPiQueries)` over Bertrand's bracket `(n, 2 * n]`. -/
def nextPrimeByCountWithQueries (pi : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  let base := pi n
  let (ans, q) := binSearchPrimeAux pi base (Nat.clog 2 n) n (2 * n)
  (ans, q + 1)

/-- The exact next prime above `n`, found by binary search on `pi`. -/
def nextPrimeByCount (pi : ℕ → ℕ) (n : ℕ) : ℕ :=
  (nextPrimeByCountWithQueries pi n).1

private lemma binSearchPrimeAux_queries_le (pi : ℕ → ℕ) (target fuel lo hi : ℕ) :
    (binSearchPrimeAux pi target fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [binSearchPrimeAux]
  | succ fuel ih =>
      unfold binSearchPrimeAux
      by_cases h1 : lo + 1 < hi
      · simp only [h1, ↓reduceIte]
        by_cases h2 : target < pi ((lo + hi) / 2)
        · simp only [h2, ↓reduceIte]
          have := ih lo ((lo + hi) / 2)
          omega
        · simp only [h2, ↓reduceIte]
          have := ih ((lo + hi) / 2) hi
          omega
      · simp [h1]

/-- Exact query-count guarantee: binary search makes at most `⌈log₂ n⌉ + 1` calls to `pi`,
regardless of how large the gap to the next prime is. -/
theorem nextPrimeByCount_queries_le (pi : ℕ → ℕ) (n : ℕ) :
    (nextPrimeByCountWithQueries pi n).2 ≤ Nat.clog 2 n + 1 := by
  unfold nextPrimeByCountWithQueries
  dsimp only
  have := binSearchPrimeAux_queries_le pi (pi n) (Nat.clog 2 n) n (2 * n)
  omega

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private lemma binSearchPrimeAux_spec (pi : ℕ → ℕ) (target : ℕ) :
    ∀ fuel lo hi : ℕ,
      lo < hi →
      hi - lo ≤ 2 ^ fuel →
      pi lo ≤ target →
      target < pi hi →
      let ans := (binSearchPrimeAux pi target fuel lo hi).1
      lo < ans ∧ ans ≤ hi ∧ pi (ans - 1) ≤ target ∧ target < pi ans := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlt hlen hlo hhi
      simp only [pow_zero] at hlen
      have heq : hi = lo + 1 := by omega
      subst heq
      simp only [binSearchPrimeAux, Nat.add_sub_cancel]
      exact ⟨by omega, le_rfl, hlo, hhi⟩
  | succ fuel ih =>
      intro lo hi hlt hlen hlo hhi
      unfold binSearchPrimeAux
      by_cases hgap : lo + 1 < hi
      · simp only [hgap, ↓reduceIte]
        by_cases hmid : target < pi ((lo + hi) / 2)
        · simp only [hmid, ↓reduceIte]
          have hlenL : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by
            rw [pow_succ'] at hlen; omega
          have ⟨h1, h2, h3, h4⟩ := ih lo ((lo + hi) / 2) (by omega) hlenL hlo hmid
          exact ⟨h1, by omega, h3, h4⟩
        · simp only [hmid, ↓reduceIte]
          have hlenR : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by
            rw [pow_succ'] at hlen; omega
          have ⟨h1, h2, h3, h4⟩ := ih ((lo + hi) / 2) hi (by omega) hlenR (by omega) hhi
          exact ⟨by omega, h2, h3, h4⟩
      · simp only [hgap, ↓reduceIte]
        have heq : hi = lo + 1 := by omega
        subst heq
        simp only [Nat.add_sub_cancel]
        exact ⟨by omega, le_rfl, hlo, hhi⟩

/-- **Exactness of Binary-Search Next-Prime**: given any exact prime-counting oracle `pi`,
`nextPrimeByCount pi n` unconditionally returns the exact least prime `> n` for every `n ≥ 1`. -/
theorem nextPrimeByCount_spec {pi : ℕ → ℕ} (hpi : ∀ x, pi x = Nat.primeCounting x)
    {n : ℕ} (hn : 1 ≤ n) :
    IsNextPrime n (nextPrimeByCount pi n) := by
  have hlen : 2 * n - n ≤ 2 ^ Nat.clog 2 n := by
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  have hhi : pi n < pi (2 * n) := by
    rw [hpi n, hpi (2 * n)]
    exact primeCounting_lt_two_mul hn
  have ⟨hgt, _, hprev, hcur⟩ :=
    binSearchPrimeAux_spec pi (pi n) (Nat.clog 2 n) n (2 * n)
      (by omega) hlen le_rfl hhi
  set ans := nextPrimeByCount pi n
  have hans_eq : ans = (binSearchPrimeAux pi (pi n) (Nat.clog 2 n) n (2 * n)).1 := rfl
  rw [← hans_eq] at hgt hprev hcur
  have hprime : ans.Prime := by
    have hlt_pc : Nat.primeCounting (ans - 1) < Nat.primeCounting ans := by
      rw [← hpi (ans - 1), ← hpi ans]
      omega
    obtain ⟨p, hp1, hp2, hpp⟩ :=
      (primeCounting_lt_iff_exists_prime (Nat.sub_le ans 1)).mp hlt_pc
    have : p = ans := by omega
    rwa [← this]
  refine ⟨hgt, hprime, ?_⟩
  intro q hnq hqp
  by_contra hltq
  have hqle : q ≤ ans - 1 := by omega
  have hqgt : Nat.primeCounting n < Nat.primeCounting q :=
    (primeCounting_lt_iff_exists_prime (by omega)).mpr ⟨q, hnq, le_rfl, hqp⟩
  have hqmono : Nat.primeCounting q ≤ Nat.primeCounting (ans - 1) :=
    Nat.monotone_primeCounting hqle
  rw [hpi n, hpi (ans - 1)] at hprev
  omega

/-- Downward Bertrand bracket: for every `n ≥ 3`, there is a prime in `((n - 1) / 2, n - 1]`. -/
lemma primeCounting_half_lt_pred {n : ℕ} (hn : 3 ≤ n) :
    Nat.primeCounting ((n - 1) / 2) < Nat.primeCounting (n - 1) := by
  have hm : 1 ≤ (n - 1) / 2 := by omega
  have h2m : 2 * ((n - 1) / 2) ≤ n - 1 := by omega
  exact (primeCounting_lt_two_mul hm).trans_le (Nat.monotone_primeCounting h2m)

/-- Computable binary-search previous-prime finder given a prime-counting function `pi`.
Returns `(prevPrime, numPiQueries)` over the downward Bertrand bracket `((n - 1) / 2, n - 1]`. -/
def prevPrimeByCountWithQueries (pi : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  let hi := n - 1
  let lo := hi / 2
  let target := pi hi - 1
  let (ans, q) := binSearchPrimeAux pi target (Nat.clog 2 n) lo hi
  (ans, q + 1)

/-- The exact previous prime below `n`, found by binary search on `pi`. -/
def prevPrimeByCount (pi : ℕ → ℕ) (n : ℕ) : ℕ :=
  (prevPrimeByCountWithQueries pi n).1

/-- Exact query-count guarantee for backward binary search: at most `⌈log₂ n⌉ + 1` calls to `pi`. -/
theorem prevPrimeByCount_queries_le (pi : ℕ → ℕ) (n : ℕ) :
    (prevPrimeByCountWithQueries pi n).2 ≤ Nat.clog 2 n + 1 := by
  unfold prevPrimeByCountWithQueries
  dsimp only
  have := binSearchPrimeAux_queries_le pi (pi (n - 1) - 1) (Nat.clog 2 n) ((n - 1) / 2) (n - 1)
  omega

/-- **Exactness of Backward Binary-Search Previous-Prime**: given any exact prime-counting
oracle `pi`, `prevPrimeByCount pi n` unconditionally returns the exact largest prime `< n`
for every `n ≥ 3`. -/
theorem prevPrimeByCount_spec {pi : ℕ → ℕ} (hpi : ∀ x, pi x = Nat.primeCounting x)
    {n : ℕ} (hn : 3 ≤ n) :
    IsPrevPrime n (prevPrimeByCount pi n) := by
  set hi := n - 1
  set lo := hi / 2
  have hlt_pc : Nat.primeCounting lo < Nat.primeCounting hi := primeCounting_half_lt_pred hn
  have hhi_pos : 1 ≤ pi hi := by
    rw [hpi hi]; omega
  have hlo_le : pi lo ≤ pi hi - 1 := by
    rw [hpi lo, hpi hi]; omega
  have htarget_lt : pi hi - 1 < pi hi := by omega
  have hlen : hi - lo ≤ 2 ^ Nat.clog 2 n := by
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  have ⟨hgt, hle_hi, hprev, hcur⟩ :=
    binSearchPrimeAux_spec pi (pi hi - 1) (Nat.clog 2 n) lo hi
      (by omega) hlen hlo_le htarget_lt
  set ans := prevPrimeByCount pi n
  have hans_eq : ans = (binSearchPrimeAux pi (pi hi - 1) (Nat.clog 2 n) lo hi).1 := rfl
  rw [← hans_eq] at hgt hle_hi hprev hcur
  have hprime : ans.Prime := by
    have hlt_step : Nat.primeCounting (ans - 1) < Nat.primeCounting ans := by
      rw [← hpi (ans - 1), ← hpi ans]
      omega
    obtain ⟨p, hp1, hp2, hpp⟩ :=
      (primeCounting_lt_iff_exists_prime (Nat.sub_le ans 1)).mp hlt_step
    have : p = ans := by omega
    rwa [← this]
  refine ⟨by omega, hprime, ?_⟩
  intro q hqn hqp
  by_contra hgtq
  have hans_lt_q : ans < q := by omega
  have hq_le_hi : q ≤ hi := by omega
  have hlt_q : Nat.primeCounting ans < Nat.primeCounting q :=
    (primeCounting_lt_iff_exists_prime (by omega)).mpr ⟨q, hans_lt_q, le_rfl, hqp⟩
  have hq_le_pc : Nat.primeCounting q ≤ Nat.primeCounting hi :=
    Nat.monotone_primeCounting hq_le_hi
  rw [hpi hi, hpi ans] at hcur
  omega

/-! ## Part 2: Primorial-Wheel Survivor Count `φ(x, a)` and Recurrence -/

/-- The `a`-th primorial wheel survivor count `φ(x, a)`: number of integers in `{1, ..., x}`
not divisible by any of the first `a` primes. -/
noncomputable def wheelCount (x a : ℕ) : ℕ :=
  (Finset.filter (fun m => ∀ i < a, ¬Nat.nth Nat.Prime i ∣ m) (Finset.Icc 1 x)).card

theorem wheelCount_zero (x : ℕ) : wheelCount x 0 = x := by
  simp [wheelCount]

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two

private lemma nth_prime_one : Nat.nth Nat.Prime 1 = 3 := by
  have hcount : Nat.count Nat.Prime 3 = 1 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hcount, Nat.nth_count Nat.prime_three]

private lemma nth_prime_two : Nat.nth Nat.Prime 2 = 5 := by
  have hcount : Nat.count Nat.Prime 5 = 2 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hcount, Nat.nth_count Nat.prime_five]

/-- **Wheel-30 Base Case**: `φ(x, 3)` equals our `O(1)` Wheel-30 counter `phi30 x`. -/
theorem wheelCount_three_eq_phi30 (x : ℕ) : wheelCount x 3 = phi30 x := by
  rw [phi30_eq_card, wheelCount]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro _
  rw [← wheel30Mask_eq_true_iff]
  simp only [wheel30Mask, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [nth_prime_zero] using h 0 (by decide)
    · simpa [nth_prime_one] using h 1 (by decide)
    · simpa [nth_prime_two] using h 2 (by decide)
  · rintro ⟨⟨h2, h3⟩, h5⟩ i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · simpa [nth_prime_zero] using h2
    · simpa [nth_prime_one] using h3
    · simpa [nth_prime_two] using h5

/-- **Primorial-Wheel Recurrence**: adding the `(a+1)`-th prime `p_a` removes exactly
`φ(⌊x / p_a⌋, a)` multiples from the `a`-th wheel's survivors. -/
theorem wheelCount_succ (x a : ℕ) :
    wheelCount x (a + 1) + wheelCount (x / Nat.nth Nat.Prime a) a = wheelCount x a := by
  set p := Nat.nth Nat.Prime a with hp_def
  have hp : p.Prime := Nat.prime_nth_prime a
  set S := Finset.filter (fun m => ∀ i < a, ¬Nat.nth Nat.Prime i ∣ m) (Finset.Icc 1 x)
  have hpart :
      (Finset.filter (fun m => ¬p ∣ m) S).card + (Finset.filter (fun m => p ∣ m) S).card =
        S.card := by
    simpa [add_comm] using card_filter_add_not S (fun m => p ∣ m)
  have hleft : (Finset.filter (fun m => ¬p ∣ m) S).card = wheelCount x (a + 1) := by
    unfold wheelCount
    congr 1
    ext m
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm, hall⟩, hnp⟩
      refine ⟨hm, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hall i hlt
      · exact hnp
    · rintro ⟨hm, hall⟩
      exact ⟨⟨hm, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall a (Nat.lt_succ_self a)⟩
  have hright : (Finset.filter (fun m => p ∣ m) S).card = wheelCount (x / p) a := by
    unfold wheelCount
    symm
    refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.mul_pos hp.pos hk.1.1, by rw [mul_comm]; exact Nat.mul_le_of_le_div p k x hk.1.2⟩, ?_⟩,
        dvd_mul_right p k⟩
      intro i hi hdiv
      rcases (Nat.prime_nth_prime i).dvd_mul.mp hdiv with hdvd_p | hdvd_k
      · have hpi : Nat.nth Nat.Prime i = p :=
          ((Nat.dvd_prime hp).mp hdvd_p).resolve_left (Nat.prime_nth_prime i).ne_one
        have := Nat.nth_injective Nat.infinite_setOfPred_prime hpi
        omega
      · exact hk.2 i hi hdvd_k
    · intro k₁ _ k₂ _ heq
      exact Nat.mul_left_cancel hp.pos heq
    · intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨k, rfl⟩ := hm.2
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hm.1.1.2)⟩, ?_⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      · intro i hi hdiv
        exact hm.1.2 i hi (dvd_mul_of_dvd_right hdiv p)
  rw [← hleft, ← hright]
  exact hpart

theorem wheelCount_succ_eq_sub (x a : ℕ) :
    wheelCount x (a + 1) = wheelCount x a - wheelCount (x / Nat.nth Nat.Prime a) a := by
  have := wheelCount_succ x a
  omega

/-! ## Part 3: Legendre's `√x` Identity and Meissel's `x^(1/3)` Identity -/

/-- Avoiding the first `π(y)` primes is equivalent to avoiding all primes `≤ y`. -/
lemma not_dvd_first_primes_iff (m y : ℕ) :
    (∀ i < Nat.primeCounting y, ¬Nat.nth Nat.Prime i ∣ m) ↔
      (∀ q : ℕ, q.Prime → q ≤ y → ¬q ∣ m) := by
  constructor
  · intro hall q hq hqy
    have hlt : Nat.count Nat.Prime q < Nat.primeCounting y := by
      rw [Nat.primeCounting, Nat.primeCounting']
      exact (Nat.count_lt_count_succ_iff.mpr hq).trans_le
        (Nat.count_monotone Nat.Prime (by omega : q + 1 ≤ y + 1))
    have hnth := hall (Nat.count Nat.Prime q) hlt
    rwa [Nat.nth_count hq] at hnth
  · intro hall i hi
    have hlt : Nat.nth Nat.Prime i < y + 1 := by
      rw [Nat.primeCounting, Nat.primeCounting'] at hi
      exact Nat.nth_lt_of_lt_count hi
    exact hall (Nat.nth Nat.Prime i) (Nat.prime_nth_prime i) (by omega)

/-- **Legendre's Exact Primorial-Wheel Identity**:
for `x ≥ 1` and `a = π(⌊√x⌋)`, `φ(x, a) + a = π(x) + 1`. -/
theorem legendre_identity {x : ℕ} (hx : 1 ≤ x) :
    wheelCount x (Nat.primeCounting x.sqrt) + Nat.primeCounting x.sqrt =
      Nat.primeCounting x + 1 := by
  set y := x.sqrt
  have hyx : y ≤ x := Nat.sqrt_le_self x
  -- Rewrite wheelCount using `not_dvd_first_primes_iff`.
  have hS :
      Finset.filter (fun m => ∀ i < Nat.primeCounting y, ¬Nat.nth Nat.Prime i ∣ m) (Finset.Icc 1 x) =
        insert 1 (Nat.primesLE x \ Nat.primesLE y) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_sdiff,
      Nat.mem_primesLE, not_dvd_first_primes_iff]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, hndvd⟩
      by_cases h1 : m = 1
      · exact Or.inl h1
      · right
        have hm2 : 2 ≤ m := by omega
        have hprime : m.Prime := by
          by_contra hnot
          have hminP : m.minFac.Prime := Nat.minFac_prime h1
          have hminLe : m.minFac ≤ y := by
            have hsq : m.minFac * m.minFac ≤ m := by
              simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnot
            exact Nat.le_sqrt.mpr (hsq.trans hmx)
          exact hndvd m.minFac hminP hminLe (Nat.minFac_dvd m)
        refine ⟨⟨hmx, hprime⟩, ?_⟩
        intro hle
        exact hndvd m hprime hle.1 dvd_rfl
    · rintro (rfl | ⟨⟨hmx, hprime⟩, hnoty⟩)
      · refine ⟨⟨le_rfl, hx⟩, fun q hq _ hdvd => ?_⟩
        exact hq.ne_one (Nat.dvd_one.mp hdvd)
      · refine ⟨⟨hprime.one_le, hmx⟩, fun q hq hqy hqm => ?_⟩
        have hqeq : q = m := ((Nat.dvd_prime hprime).mp hqm).resolve_left hq.ne_one
        subst hqeq
        exact hnoty ⟨hqy, hprime⟩
  have h1not : (1 : ℕ) ∉ Nat.primesLE x \ Nat.primesLE y := by
    simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hcard : wheelCount x (Nat.primeCounting y) =
      1 + (Nat.primeCounting x - Nat.primeCounting y) := by
    unfold wheelCount
    rw [hS, Finset.card_insert_of_notMem h1not, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Nat.primesLE_mono hyx),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    omega
  have hle : Nat.primeCounting y ≤ Nat.primeCounting x := Nat.monotone_primeCounting hyx
  omega

/-- Meissel's semiprime correction `P₂(x, y)`: count of semiprimes `p * q ≤ x` with
`y < p ≤ q` (equivalently `y < p ≤ √x` and `p ≤ q ≤ ⌊x / p⌋`). -/
def meisselP2 (x y : ℕ) : ℕ :=
  ∑ p ∈ (Nat.primesLE x.sqrt).filter (fun p => y < p),
    (Nat.primeCounting (x / p) - Nat.primeCounting (p - 1))

/-- **Meissel's Exact Cube-Root Primorial-Wheel Identity**:
for any `x ≥ 1` and cutoff `y ≤ x` with `x < (y + 1)^3` (such as `y = ⌊x^(1/3)⌋`),
every composite surviving the `π(y)`-th primorial wheel is a semiprime `p * q`, giving
`φ(x, π(y)) + π(y) = π(x) + 1 + P₂(x, y)`. -/
theorem meissel_identity {x y : ℕ} (hx : 1 ≤ x) (hyx : y ≤ x) (hcub : x < (y + 1) ^ 3) :
    wheelCount x (Nat.primeCounting y) + Nat.primeCounting y =
      Nat.primeCounting x + 1 + meisselP2 x y := by
  classical
  set S := Finset.filter (fun m => ∀ q : ℕ, q.Prime → q ≤ y → ¬q ∣ m) (Finset.Icc 1 x)
  have hwc : wheelCount x (Nat.primeCounting y) = S.card := by
    unfold wheelCount
    congr 1
    ext m
    simp only [S, Finset.mem_filter, not_dvd_first_primes_iff]
  set P := Nat.primesLE x \ Nat.primesLE y
  set C := S.filter (fun m => 2 ≤ m ∧ ¬m.Prime)
  -- Partition `S` into `{1}`, `P` (primes in `(y, x]`), and `C` (composites in `S`).
  have hP_sub : P ⊆ S := by
    intro m hm
    simp only [P, Finset.mem_sdiff, Nat.mem_primesLE] at hm
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hm.1.2.one_le, hm.1.1⟩, fun q hq hqy hqm => ?_⟩
    have hqeq : q = m := ((Nat.dvd_prime hm.1.2).mp hqm).resolve_left hq.ne_one
    subst hqeq
    exact hm.2 ⟨hqy, hm.1.2⟩
  have hS_eq : S = insert 1 (P ∪ C) := by
    ext m
    simp only [Finset.mem_insert, Finset.mem_union, C, Finset.mem_filter]
    constructor
    · intro hm
      by_cases h1 : m = 1
      · exact Or.inl h1
      · right
        have hm1 : 1 ≤ m ∧ m ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1)
        by_cases hp : m.Prime
        · left
          simp only [P, Finset.mem_sdiff, Nat.mem_primesLE]
          refine ⟨⟨hm1.2, hp⟩, ?_⟩
          intro hmy
          exact (Finset.mem_filter.mp hm).2 m hp hmy.1 dvd_rfl
        · exact Or.inr ⟨hm, by omega, hp⟩
    · rintro (rfl | hP | hC)
      · simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, hx⟩, fun q hq _ hdvd => hq.ne_one (Nat.dvd_one.mp hdvd)⟩
      · exact hP_sub hP
      · exact hC.1
  have hdisjPC : Disjoint P C := by
    refine Finset.disjoint_left.mpr ?_
    intro m hP hC
    have hp : m.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hP).1).2
    exact (Finset.mem_filter.mp hC).2.2 hp
  have h1not : (1 : ℕ) ∉ P ∪ C := by
    simp only [Finset.mem_union, P, C, Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter]
    rintro (⟨⟨_, hp⟩, _⟩ | ⟨_, h2, _⟩)
    · exact Nat.not_prime_one hp
    · omega
  -- Biject `C` with the sigma finset of prime pairs `(p, q)` with `y < p ≤ √x` and `p ≤ q ≤ x/p`.
  set B := (Nat.primesLE x.sqrt).filter (fun p => y < p)
  set Pairs := B.sigma (fun p => (Nat.primesLE (x / p)).filter (fun q => p ≤ q))
  have hC_card : C.card = Pairs.card := by
    symm
    refine Finset.card_bij (fun pq _ => pq.1 * pq.2) ?_ ?_ ?_
    · rintro ⟨p, q⟩ hpq
      simp only [Pairs, B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_primesLE] at hpq
      rcases hpq with ⟨⟨⟨hp_sq, hp⟩, hpy⟩, ⟨⟨hq_div, hq⟩, hpq_le⟩⟩
      simp only [C, S, Finset.mem_filter, Finset.mem_Icc]
      have h2pq : 2 ≤ p * q := le_trans hp.two_le (Nat.le_mul_of_pos_right p hq.pos)
      refine ⟨⟨⟨by omega, by rw [mul_comm]; exact Nat.mul_le_of_le_div p q x hq_div⟩, ?_⟩, h2pq, ?_⟩
      · intro r hr hry hrm
        rcases hr.dvd_mul.mp hrm with hrp | hrq
        · have := ((Nat.dvd_prime hp).mp hrp).resolve_left hr.ne_one; omega
        · have := ((Nat.dvd_prime hq).mp hrq).resolve_left hr.ne_one; omega
      · exact Nat.not_prime_mul hp.ne_one hq.ne_one
    · rintro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
      simp only [Pairs, B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_primesLE] at h₁ h₂
      have hp1_min : (p₁ * q₁).minFac = p₁ := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd h₁.1.1.2.two_le (dvd_mul_right p₁ q₁)
        · have hminP : (p₁ * q₁).minFac.Prime :=
            Nat.minFac_prime (by
              have h1' : 2 ≤ p₁ * q₁ := le_trans h₁.1.1.2.two_le (Nat.le_mul_of_pos_right p₁ h₁.2.1.2.pos)
              omega)
          rcases hminP.dvd_mul.mp (Nat.minFac_dvd (p₁ * q₁)) with hd1 | hd2
          · have := ((Nat.dvd_prime h₁.1.1.2).mp hd1).resolve_left hminP.ne_one; omega
          · have := ((Nat.dvd_prime h₁.2.1.2).mp hd2).resolve_left hminP.ne_one; omega
      have hp2_min : (p₂ * q₂).minFac = p₂ := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd h₂.1.1.2.two_le (dvd_mul_right p₂ q₂)
        · have hminP : (p₂ * q₂).minFac.Prime :=
            Nat.minFac_prime (by
              have h2' : 2 ≤ p₂ * q₂ := le_trans h₂.1.1.2.two_le (Nat.le_mul_of_pos_right p₂ h₂.2.1.2.pos)
              omega)
          rcases hminP.dvd_mul.mp (Nat.minFac_dvd (p₂ * q₂)) with hd1 | hd2
          · have := ((Nat.dvd_prime h₂.1.1.2).mp hd1).resolve_left hminP.ne_one; omega
          · have := ((Nat.dvd_prime h₂.2.1.2).mp hd2).resolve_left hminP.ne_one; omega
      have hp_eq : p₁ = p₂ := by rw [← hp1_min, heq, hp2_min]
      subst hp_eq
      have hq_eq : q₁ = q₂ := Nat.mul_left_cancel h₁.1.1.2.pos heq
      subst hq_eq
      rfl
    · intro m hm
      simp only [C, S, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨⟨hm1, hmx⟩, hndvd⟩, hm2, hm_np⟩
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_sq : p * p ≤ m := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hm_np
      have hp_sqrt : p ≤ x.sqrt := Nat.le_sqrt.mpr (hp_sq.trans hmx)
      have hpy : y < p := by
        by_contra hle
        exact hndvd p hp (by omega) hpm
      set q := m / p
      have hmq : p * q = m := Nat.mul_div_cancel' hpm
      have hpq_le : p ≤ q := by
        have : p * p ≤ p * q := by rwa [hmq]
        exact Nat.le_of_mul_le_mul_left this hp.pos
      have hq_div : q ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm, hmq]; exact hmx)
      -- Crucial cube-root step: `q` MUST be prime because `x < (y + 1)^3`!
      have hq_prime : q.Prime := by
        by_contra hq_np
        have hq2 : 2 ≤ q := le_trans hp.two_le hpq_le
        set r := q.minFac
        have hr : r.Prime := Nat.minFac_prime (by omega)
        have hr_sq : r * r ≤ q := by
          simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hq_np
        have hrm : r ∣ m := (Nat.minFac_dvd q).trans (by rw [← hmq]; exact dvd_mul_left q p)
        have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrm
        have hy1_p : y + 1 ≤ p := hpy
        have hy1_r : y + 1 ≤ r := le_trans hy1_p hpr
        have h3 : (y + 1) ^ 3 ≤ m := by
          calc (y + 1) ^ 3 = (y + 1) * ((y + 1) * (y + 1)) := by ring
            _ ≤ p * (r * r) := Nat.mul_le_mul hy1_p (Nat.mul_le_mul hy1_r hy1_r)
            _ ≤ p * q := Nat.mul_le_mul_left p hr_sq
            _ = m := hmq
        omega
      refine ⟨⟨p, q⟩, ?_, hmq⟩
      simp only [Pairs, B, Finset.mem_sigma, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨⟨⟨hp_sqrt, hp⟩, hpy⟩, ⟨⟨hq_div, hq_prime⟩, hpq_le⟩⟩
  -- Express `Pairs.card` as `meisselP2 x y`.
  have hPairs_card : Pairs.card = meisselP2 x y := by
    simp only [Pairs, Finset.card_sigma, meisselP2, B]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hpsq : p * p ≤ x := Nat.le_sqrt.mp hp.1.1
    have hp_le_div : p - 1 ≤ x / p := by
      have : p ≤ x / p := (Nat.le_div_iff_mul_le hp.1.2.pos).mpr hpsq
      omega
    have hfilt :
        (Nat.primesLE (x / p)).filter (fun q => p ≤ q) =
          Nat.primesLE (x / p) \ Nat.primesLE (p - 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hqp⟩
        exact ⟨⟨hq1, hq2⟩, fun h => by omega⟩
      · rintro ⟨⟨hq1, hq2⟩, hnot⟩
        refine ⟨⟨hq1, hq2⟩, ?_⟩
        by_contra hlt
        exact hnot ⟨by omega, hq2⟩
    rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr (Nat.primesLE_mono hp_le_div),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  -- Assemble the counts.
  have hP_card : P.card = Nat.primeCounting x - Nat.primeCounting y := by
    simp only [P, Finset.card_sdiff, Finset.inter_eq_left.mpr (Nat.primesLE_mono hyx),
      Nat.primesLE_card_eq_primeCounting]
  have hS_card : S.card = 1 + P.card + C.card := by
    rw [hS_eq, Finset.card_insert_of_notMem h1not, Finset.card_union_of_disjoint hdisjPC]
    omega
  have hle_pc : Nat.primeCounting y ≤ Nat.primeCounting x := Nat.monotone_primeCounting hyx
  rw [hwc, hS_card, hP_card, hC_card, hPairs_card]
  omega

theorem meissel_primeCounting_eq {x y : ℕ} (hx : 1 ≤ x) (hyx : y ≤ x) (hcub : x < (y + 1) ^ 3) :
    Nat.primeCounting x =
      wheelCount x (Nat.primeCounting y) + Nat.primeCounting y - 1 - meisselP2 x y := by
  have := meissel_identity hx hyx hcub
  omega

/-! ## Part 4: Fully Computable Wheel-30 Prime Counter & Binary-Search Next-Prime -/

/-- Computable Wheel-30-anchored Legendre `φ`: evaluates the wheel recurrence down to
the `O(1)` Wheel-30 base case `phi30 x`. -/
def wheel30PhiList : List ℕ → ℕ → ℕ
  | [], x => phi30 x
  | p :: ps, x =>
      if x = 0 then 0
      else wheel30PhiList ps x - wheel30PhiList ps (x / p)

/-- Correctness of `wheel30PhiList`: for any duplicate-free list `ps` of primes `> 5`,
it computes the exact count of integers in `{1, ..., x}` coprime to `30` and avoiding `ps`. -/
theorem wheel30PhiList_eq_card :
    ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime ∧ 5 < p) →
      ∀ x : ℕ,
        wheel30PhiList ps x =
          (Finset.filter (fun m => m.Coprime 30 ∧ ∀ p ∈ ps, ¬p ∣ m) (Finset.Icc 1 x)).card
  | [], _, _, x => by
      simp [wheel30PhiList, phi30_eq_card]
  | p :: ps, hnd, hpr, x => by
      rcases List.nodup_cons.mp hnd with ⟨hp_not_in, hnd_ps⟩
      have hp : p.Prime := (hpr p List.mem_cons_self).1
      have hp5 : 5 < p := (hpr p List.mem_cons_self).2
      have hpr_ps : ∀ q ∈ ps, q.Prime ∧ 5 < q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
      unfold wheel30PhiList
      split_ifs with hx0
      · subst hx0; simp
      · rw [wheel30PhiList_eq_card ps hnd_ps hpr_ps x,
            wheel30PhiList_eq_card ps hnd_ps hpr_ps (x / p)]
        set S := Finset.filter (fun m => m.Coprime 30 ∧ ∀ q ∈ ps, ¬q ∣ m) (Finset.Icc 1 x)
        have hpart :
            (Finset.filter (fun m => ¬p ∣ m) S).card + (Finset.filter (fun m => p ∣ m) S).card =
              S.card := by
          simpa [add_comm] using card_filter_add_not S (fun m => p ∣ m)
        have hleft :
            (Finset.filter (fun m => ¬p ∣ m) S).card =
              (Finset.filter (fun m => m.Coprime 30 ∧ ∀ q ∈ p :: ps, ¬q ∣ m)
                (Finset.Icc 1 x)).card := by
          congr 1
          ext m
          simp only [S, Finset.mem_filter, Finset.mem_Icc, List.mem_cons, forall_eq_or_imp]
          tauto
        have hright :
            (Finset.filter (fun m => p ∣ m) S).card =
              (Finset.filter (fun m => m.Coprime 30 ∧ ∀ q ∈ ps, ¬q ∣ m)
                (Finset.Icc 1 (x / p))).card := by
          symm
          refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            simp only [S, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨⟨Nat.mul_pos hp.pos hk.1.1, by rw [mul_comm]; exact Nat.mul_le_of_le_div p k x hk.1.2⟩, ?_, ?_⟩,
              dvd_mul_right p k⟩
            · exact (prime_coprime_30 hp hp5).mul_left hk.2.1
            · intro q hq hqpk
              have hqp : q.Prime := (hpr_ps q hq).1
              rcases hqp.dvd_mul.mp hqpk with hd1 | hd2
              · have hqeq : q = p := ((Nat.dvd_prime hp).mp hd1).resolve_left hqp.ne_one
                subst hqeq
                exact hp_not_in hq
              · exact hk.2.2 q hq hd2
          · intro k₁ _ k₂ _ heq
            exact Nat.mul_left_cancel hp.pos heq
          · intro m hm
            simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
            obtain ⟨k, rfl⟩ := hm.2
            refine ⟨k, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hm.1.1.2)⟩,
              hm.1.2.1.coprime_mul_left, ?_⟩
            · by_contra hk0
              have : k = 0 := by omega
              subst this
              omega
            · intro q hq hqk
              exact hm.1.2.2 q hq (dvd_mul_of_dvd_right hqk p)
        omega

/-- Computable list of primes `q` with `5 < q ≤ bound`. -/
def primesAboveFive (bound : ℕ) : List ℕ :=
  (List.range (bound + 1)).filter (fun q => 5 < q && decide q.Prime)

/-- Fully computable Wheel-30-anchored Legendre prime counter `π(x)`.
Uses only primes up to `√x` (never sieving up to `x`) and collapses the first 3 primes
into the `O(1)` Wheel-30 formula `phi30`. -/
def wheel30Pi (x : ℕ) : ℕ :=
  if x < 25 then
    ((List.range (x + 1)).filter (fun p => decide p.Prime)).length
  else
    let ps := primesAboveFive x.sqrt
    wheel30PhiList ps x + ps.length + 2

private lemma mem_primesAboveFive {bound q : ℕ} :
    q ∈ primesAboveFive bound ↔ q ≤ bound ∧ 5 < q ∧ q.Prime := by
  simp only [primesAboveFive, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

private lemma nodup_primesAboveFive (bound : ℕ) : (primesAboveFive bound).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma length_primesAboveFive_add_three {y : ℕ} (hy : 5 ≤ y) :
    (primesAboveFive y).length + 3 = Nat.primeCounting y := by
  have hcard :
      (primesAboveFive y).length =
        (Finset.filter (fun q => 5 < q) (Nat.primesLE y)).card := by
    rw [← List.toFinset_card_of_nodup (nodup_primesAboveFive y)]
    congr 1
    ext q
    simp only [List.mem_toFinset, mem_primesAboveFive, Finset.mem_filter, Nat.mem_primesLE]
    tauto
  have hsmall :
      (Finset.filter (fun q => ¬5 < q) (Nat.primesLE y)).card = 3 := by
    have heq : Finset.filter (fun q => ¬5 < q) (Nat.primesLE y) = {2, 3, 5} := by
      ext q
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hq⟩, hle⟩
        have hq5 : q ≤ 5 := by omega
        interval_cases q <;> first | exact absurd hq (by decide) | decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
        · exact ⟨⟨by omega, Nat.prime_three⟩, by omega⟩
        · exact ⟨⟨by omega, Nat.prime_five⟩, by omega⟩
    rw [heq]
    decide
  have htot := card_filter_add_not (Nat.primesLE y) (fun q => 5 < q)
  rw [Nat.primesLE_card_eq_primeCounting] at htot
  omega

/-- **Exactness of the computable Wheel-30 prime counter**: `wheel30Pi x = π(x)` for ALL `x`. -/
theorem wheel30Pi_eq (x : ℕ) : wheel30Pi x = Nat.primeCounting x := by
  unfold wheel30Pi
  split_ifs with hlt
  · have hnd : ((List.range (x + 1)).filter (fun p => decide p.Prime)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnd, ← Nat.primesLE_card_eq_primeCounting]
    congr 1
    ext p
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · have h5 : 5 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
    have hphi : wheel30PhiList (primesAboveFive x.sqrt) x =
        wheelCount x (Nat.primeCounting x.sqrt) := by
      rw [wheel30PhiList_eq_card _ (nodup_primesAboveFive x.sqrt)
        (fun p hp => ⟨(mem_primesAboveFive.mp hp).2.2, (mem_primesAboveFive.mp hp).2.1⟩)]
      unfold wheelCount
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff,
        not_dvd_first_primes_iff]
      intro _
      constructor
      · rintro ⟨hcop, hall⟩ q hq hqle hqm
        by_cases hq5 : 5 < q
        · exact hall q (mem_primesAboveFive.mpr ⟨hqle, hq5, hq⟩) hqm
        · have hq30 : q ∣ 30 := by
            have hq2 : 2 ≤ q := hq.two_le
            have hq5' : q ≤ 5 := by omega
            interval_cases q <;> first | exact absurd hq (by decide) | decide
          exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hcop hqm hq30)
      · intro hall
        refine ⟨?_, fun q hq => hall q (mem_primesAboveFive.mp hq).2.2 (mem_primesAboveFive.mp hq).1⟩
        rw [← wheel30Mask_eq_true_iff]
        simp only [wheel30Mask, Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
        exact ⟨⟨hall 2 Nat.prime_two (by omega), hall 3 Nat.prime_three (by omega)⟩,
          hall 5 Nat.prime_five (by omega)⟩
    have hleg := legendre_identity (by omega : 1 ≤ x)
    have hlen := length_primesAboveFive_add_three h5
    dsimp only
    omega

/-- **Fully Computable, Machine-Verified Binary-Search Next-Prime Finder** powered by
the Wheel-30 prime counter `wheel30Pi`. -/
def wheel30NextPrime (n : ℕ) : ℕ :=
  nextPrimeByCount wheel30Pi n

/-- `wheel30NextPrime n` is unconditionally guaranteed to return the exact next prime `> n`
for every `n ≥ 1`, using at most `⌈log₂ n⌉ + 1` evaluations of `wheel30Pi`. -/
theorem wheel30NextPrime_spec {n : ℕ} (hn : 1 ≤ n) :
    IsNextPrime n (wheel30NextPrime n) :=
  nextPrimeByCount_spec wheel30Pi_eq hn

theorem wheel30NextPrime_queries_le (n : ℕ) :
    (nextPrimeByCountWithQueries wheel30Pi n).2 ≤ Nat.clog 2 n + 1 :=
  nextPrimeByCount_queries_le wheel30Pi n

/-- **Fully Computable, Machine-Verified Backward Binary-Search Previous-Prime Finder**
powered by the Wheel-30 prime counter `wheel30Pi`. -/
def wheel30PrevPrime (n : ℕ) : ℕ :=
  prevPrimeByCount wheel30Pi n

/-- `wheel30PrevPrime n` unconditionally returns the exact largest prime `< n` for every `n ≥ 3`,
using at most `⌈log₂ n⌉ + 1` evaluations of `wheel30Pi`. -/
theorem wheel30PrevPrime_spec {n : ℕ} (hn : 3 ≤ n) :
    IsPrevPrime n (wheel30PrevPrime n) :=
  prevPrimeByCount_spec wheel30Pi_eq hn

theorem wheel30PrevPrime_queries_le (n : ℕ) :
    (prevPrimeByCountWithQueries wheel30Pi n).2 ≤ Nat.clog 2 n + 1 :=
  prevPrimeByCount_queries_le wheel30Pi n

/-! ## Concrete verified checks -/

example : wheel30NextPrime 100 = 101 := by
  have ⟨hgt, _, hmin⟩ := wheel30NextPrime_spec (n := 100) (by decide)
  have hle : wheel30NextPrime 100 ≤ 101 := hmin 101 (by decide) (by norm_num)
  omega

example : wheel30NextPrime 113 = 127 := by
  have ⟨hgt, hpr, hmin⟩ := wheel30NextPrime_spec (n := 113) (by decide)
  have hle : wheel30NextPrime 113 ≤ 127 := hmin 127 (by decide) (by norm_num)
  set ans := wheel30NextPrime 113
  have hge : 127 ≤ ans := by
    by_contra hlt
    have : 114 ≤ ans ∧ ans ≤ 126 := ⟨by omega, by omega⟩
    interval_cases ans <;> norm_num at hpr
  omega

example : wheel30PrevPrime 100 = 97 := by
  have ⟨hlt, hpr, hmax⟩ := wheel30PrevPrime_spec (n := 100) (by decide)
  have hge : 97 ≤ wheel30PrevPrime 100 := hmax 97 (by decide) (by norm_num)
  set ans := wheel30PrevPrime 100
  have hle : ans ≤ 97 := by
    by_contra hgt
    have : 98 ≤ ans ∧ ans ≤ 99 := ⟨by omega, by omega⟩
    interval_cases ans <;> norm_num at hpr
  omega

example : wheel30PrevPrime 127 = 113 := by
  have ⟨hlt, hpr, hmax⟩ := wheel30PrevPrime_spec (n := 127) (by decide)
  have hge : 113 ≤ wheel30PrevPrime 127 := hmax 113 (by decide) (by norm_num)
  set ans := wheel30PrevPrime 127
  have hle : ans ≤ 113 := by
    by_contra hgt
    have : 114 ≤ ans ∧ ans ≤ 126 := ⟨by omega, by omega⟩
    interval_cases ans <;> norm_num at hpr
  omega

example : (nextPrimeByCountWithQueries wheel30Pi 1000).2 ≤ 11 :=
  (wheel30NextPrime_queries_le 1000).trans (by decide)

example : (prevPrimeByCountWithQueries wheel30Pi 1000).2 ≤ 11 :=
  (wheel30PrevPrime_queries_le 1000).trans (by decide)

end Primorial
