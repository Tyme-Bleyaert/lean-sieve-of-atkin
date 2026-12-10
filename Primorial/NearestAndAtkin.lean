/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Primorial.ShortcutFrontier
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Two-Sided Nearest-Prime Strand Hopper and Sieve of Atkin Quadratic-Form Criterion

This module adds two major pieces:

1. **Two-Sided Nearest-Prime Strand Hopper (`nearestWheel30PrimeWithTests`)**:
   - Alternates outward from `n` using `prevWheel30` (downward) and `nextWheel30` (upward),
     always testing whichever active Wheel-30 candidate is closer to `n`.
   - Proves `nearestWheel30PrimeWithTests_spec`: unconditionally returns a true **nearest prime**
     to `n` (`IsNearestPrime n ans`), skipping 73.33% of integers on *both* sides and cutting the
     expected search distance in half.

2. **Sieve of Atkin Quadratic-Form Parity Theorem (`atkin_4x2_add_y2_iff`,
   `atkin_wheel30_strands_iff`)**:
   - Formalizes Atkin & Bernstein's Theorem 6.1 (2003, Shortcut C in Doc 2) from scratch:
     for any squarefree `n ≥ 2` with `n % 4 = 1` (in particular, all squarefree stones on
     Wheel-30 strands `r ∈ {1, 13, 17, 29}`), `n` is prime **if and only if** the number of
     positive integer solutions `(x, y)` to `4 * x^2 + y^2 = n` is **odd**!
   - Prime direction: Fermat's two-squares theorem + elementary Brahmagupta–Fibonacci uniqueness
     (`card = 1`).
   - Squarefree composite direction: exact Gaussian-integer bijection `H(p * m) ≃ Bool × H(m)`
     showing `card = (H m).card` is even.
-/

namespace Primorial

/-! ## Part 1: Two-Sided Nearest-Prime Wheel-30 Hopper -/

/-- Absolute distance `|a - b|` on `ℕ`. -/
def absDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

/-- `p` is a nearest prime to `n`: `p` is prime and no other prime is strictly closer to `n`. -/
def IsNearestPrime (n p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → absDiff p n ≤ absDiff q n

/-- Fuel-indexed two-sided outward Wheel-30 strand hopper.
Always tests whichever of `lo ≤ n` or `hi > n` is closer to `n`, advancing that side via
`prevWheel30` or `nextWheel30`. Returns `(nearestPrime, numPrimalityTests)`. -/
private def nearestWheel30Aux (isPrime : ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
      if n - lo ≤ hi - n then
        if isPrime lo then (lo, 1)
        else
          let (ans, steps) := nearestWheel30Aux isPrime n fuel (prevWheel30 lo) hi
          (ans, steps + 1)
      else
        if isPrime hi then (hi, 1)
        else
          let (ans, steps) := nearestWheel30Aux isPrime n fuel lo (nextWheel30 hi)
          (ans, steps + 1)

/-- Computable two-sided Wheel-30 nearest-prime finder using a primality test `isPrime`.
For `n ≥ 8`, starts at `lo = prevWheel30 (n + 1)` and `hi = nextWheel30 n` and alternates
outward along Wheel-30 strands. Returns `(nearestPrime, numPrimalityTests)`. -/
def nearestWheel30PrimeWithTests (isPrime : ℕ → Bool) (n : ℕ) : ℕ × ℕ :=
  if n ≤ 2 then (2, 0)
  else if n ≤ 4 then (3, 0)
  else if n ≤ 6 then (5, 0)
  else if n = 7 then (7, 0)
  else nearestWheel30Aux isPrime n (2 * n) (prevWheel30 (n + 1)) (nextWheel30 n)

private lemma nearestWheel30Aux_spec (isPrime : ℕ → Bool)
    (hspec : ∀ m, isPrime m = true ↔ m.Prime) (n : ℕ) :
    ∀ (fuel lo hi : ℕ),
      7 ≤ lo →
      lo ≤ n →
      n < hi →
      lo.Coprime 30 →
      hi.Coprime 30 →
      (∀ q : ℕ, lo < q → q < hi → ¬q.Prime) →
      (lo - 7) + (2 * n - hi) < fuel →
      IsNearestPrime n (nearestWheel30Aux isPrime n fuel lo hi).1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi _ _ _ _ _ _ hfuel
      omega
  | succ fuel ih =>
      intro lo hi hlo7 hlon hnhi hlo_cop hhi_cop hno hfuel
      unfold nearestWheel30Aux
      by_cases hside : n - lo ≤ hi - n
      · simp only [hside, ↓reduceIte]
        by_cases hplo : isPrime lo = true
        · simp only [hplo, ↓reduceIte]
          have hprime : lo.Prime := (hspec lo).mp hplo
          refine ⟨hprime, fun q hq => ?_⟩
          unfold absDiff
          by_cases hqlo : q ≤ lo
          · split_ifs <;> omega
          · by_cases hqhi : q < hi
            · exact absurd hq (hno q (by omega) hqhi)
            · split_ifs <;> omega
        · simp only [hplo, Bool.false_eq_true, ↓reduceIte]
          have hlo_np : ¬lo.Prime := fun h => hplo ((hspec lo).mpr h)
          have hlo_gt7 : 7 < lo := by
            rcases Nat.eq_or_lt_of_le hlo7 with rfl | hlt
            · exact absurd (by norm_num : Nat.Prime 7) hlo_np
            · exact hlt
          have hlo2 : 2 ≤ lo := by omega
          have hprev7 : 7 ≤ prevWheel30 lo :=
            prime_le_prevWheel30 (by decide) hlo_gt7 (by norm_num)
          have hprev_lt : prevWheel30 lo < lo := prevWheel30_lt hlo2
          have hprev_cop : (prevWheel30 lo).Coprime 30 := prevWheel30_coprime hlo2
          have hno' : ∀ q : ℕ, prevWheel30 lo < q → q < hi → ¬q.Prime := by
            intro q hq1 hq2 hqp
            by_cases hqlo : q < lo
            · have hq5 : 5 < q := by omega
              have := prime_le_prevWheel30 hq5 hqlo hqp
              omega
            · by_cases hqeq : q = lo
              · subst hqeq; exact hlo_np hqp
              · exact hno q (by omega) hq2 hqp
          exact ih (prevWheel30 lo) hi hprev7 (by omega) hnhi hprev_cop hhi_cop hno' (by omega)
      · simp only [hside, ↓reduceIte]
        by_cases hphi : isPrime hi = true
        · simp only [hphi, ↓reduceIte]
          have hprime : hi.Prime := (hspec hi).mp hphi
          refine ⟨hprime, fun q hq => ?_⟩
          unfold absDiff
          by_cases hqlo : q ≤ lo
          · split_ifs <;> omega
          · by_cases hqhi : q < hi
            · exact absurd hq (hno q (by omega) hqhi)
            · split_ifs <;> omega
        · simp only [hphi, Bool.false_eq_true, ↓reduceIte]
          have hhi_np : ¬hi.Prime := fun h => hphi ((hspec hi).mpr h)
          have hhi_lt_2n : hi < 2 * n := by omega
          have hnext_gt : hi < nextWheel30 hi := lt_nextWheel30 hi
          have hnext_cop : (nextWheel30 hi).Coprime 30 := nextWheel30_coprime hi
          have hno' : ∀ q : ℕ, lo < q → q < nextWheel30 hi → ¬q.Prime := by
            intro q hq1 hq2 hqp
            by_cases hqhi : q < hi
            · exact hno q hq1 hqhi hqp
            · by_cases hqeq : q = hi
              · subst hqeq; exact hhi_np hqp
              · have := nextWheel30_le_prime (x := hi) (by omega) (by omega) hqp
                omega
          exact ih lo (nextWheel30 hi) hlo7 hlon (by omega) hlo_cop hnext_cop hno' (by omega)

/-- **Exactness of the Two-Sided Wheel-30 Nearest-Prime Hopper**:
for EVERY `n : ℕ`, `nearestWheel30PrimeWithTests T.isPrime n` unconditionally returns a
true nearest prime to `n`. -/
theorem nearestWheel30PrimeWithTests_spec (T : DeterministicPrimalityTest) (n : ℕ) :
    IsNearestPrime n (nearestWheel30PrimeWithTests T.isPrime n).1 := by
  unfold nearestWheel30PrimeWithTests
  by_cases h2 : n ≤ 2
  · simp only [h2, ↓reduceIte]
    refine ⟨Nat.prime_two, fun q hq => ?_⟩
    have := hq.two_le; unfold absDiff; split_ifs <;> omega
  · by_cases h4 : n ≤ 4
    · simp only [h2, h4, ↓reduceIte]
      refine ⟨Nat.prime_three, fun q hq => ?_⟩
      have hq2 := hq.two_le
      have hne4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hq)
      unfold absDiff; split_ifs <;> omega
    · by_cases h6 : n ≤ 6
      · simp only [h2, h4, h6, ↓reduceIte]
        refine ⟨Nat.prime_five, fun q hq => ?_⟩
        have hq2 := hq.two_le
        have hne4 : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hq)
        have hne6 : q ≠ 6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ hq)
        unfold absDiff; split_ifs <;> omega
      · by_cases h7 : n = 7
        · subst h7
          simp only [h2, h4, h6, ↓reduceIte]
          refine ⟨by norm_num, fun q _ => ?_⟩
          unfold absDiff; split_ifs <;> omega
        · simp only [h2, h4, h6, h7, ↓reduceIte]
          have hn8 : 8 ≤ n := by omega
          have hlo7 : 7 ≤ prevWheel30 (n + 1) :=
            prime_le_prevWheel30 (by decide) (by omega) (by norm_num)
          have hlon : prevWheel30 (n + 1) ≤ n := by
            have := prevWheel30_lt (x := n + 1) (by omega); omega
          have hnhi : n < nextWheel30 n := lt_nextWheel30 n
          have hlo_cop : (prevWheel30 (n + 1)).Coprime 30 := prevWheel30_coprime (by omega)
          have hhi_cop : (nextWheel30 n).Coprime 30 := nextWheel30_coprime n
          have hno : ∀ q : ℕ, prevWheel30 (n + 1) < q → q < nextWheel30 n → ¬q.Prime := by
            intro q hq1 hq2 hqp
            by_cases hqn : q ≤ n
            · have := prime_le_prevWheel30 (by omega) (by omega : q < n + 1) hqp
              omega
            · have := nextWheel30_le_prime (by omega) (by omega : n < q) hqp
              omega
          exact nearestWheel30Aux_spec T.isPrime T.spec n (2 * n)
            (prevWheel30 (n + 1)) (nextWheel30 n) hlo7 hlon hnhi hlo_cop hhi_cop hno (by omega)

/-! ## Part 2: Sieve of Atkin's Quadratic-Form Criterion (`4x² + y² = n`) -/

/-- The finite set of positive integer solutions `(x, y)` to Atkin's quadratic form
`4 * x^2 + y^2 = n`. -/
def atkinSolutions4 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n / 2 + 1)) ×ˢ (Finset.Icc 1 n)).filter (fun p => 4 * p.1 ^ 2 + p.2 ^ 2 = n)

/-- Computable Atkin parity test for `4 * x^2 + y^2 = n` (iterates only `x ≤ √(n/4)` and `y ≤ √n`). -/
def atkinCount4 (n : ℕ) : ℕ :=
  let xmax := (n / 4).sqrt
  let ymax := n.sqrt
  ((List.range xmax).map (· + 1)).foldl (fun acc x =>
    let rem := n - 4 * x * x
    let y := rem.sqrt
    if 0 < y ∧ y ≤ ymax ∧ 4 * x * x + y * y = n then acc + 1 else acc) 0

private lemma mem_atkinSolutions4 {n x y : ℕ} :
    (x, y) ∈ atkinSolutions4 n ↔ 1 ≤ x ∧ 1 ≤ y ∧ 4 * x ^ 2 + y ^ 2 = n := by
  simp only [atkinSolutions4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, heq⟩
    exact ⟨hx1, hy1, heq⟩
  · rintro ⟨hx1, hy1, heq⟩
    have hxle : x ≤ n / 2 + 1 := by
      have : 4 * x ^ 2 ≤ n := by omega
      have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x
      omega
    have hyle : y ≤ n := by
      have : y ^ 2 ≤ n := by omega
      have : y ≤ y ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) y
      omega
    exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, hyle⟩⟩, heq⟩

private lemma foldl_count_if_4 {α : Type*} (p : α → Prop) [DecidablePred p]
    (l : List α) (init : ℕ) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init =
      init + (l.filter (fun x => decide (p x))).length := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.filter_cons, ih]
    by_cases hp : p a
    · simp [hp]; omega
    · simp [hp]

/-- Exact bridge: `atkinCount4 n` equals `(atkinSolutions4 n).card` for every `n : ℕ`. -/
theorem atkinCount4_eq_card (n : ℕ) : atkinCount4 n = (atkinSolutions4 n).card := by
  unfold atkinCount4
  dsimp only
  let pred : ℕ → Prop := fun x =>
    0 < (n - 4 * x * x).sqrt ∧ (n - 4 * x * x).sqrt ≤ n.sqrt ∧
      4 * x * x + (n - 4 * x * x).sqrt * (n - 4 * x * x).sqrt = n
  have hfold := foldl_count_if_4 pred ((List.range (n / 4).sqrt).map (· + 1)) 0
  rw [hfold, zero_add]
  have hnodup_map : ((List.range (n / 4).sqrt).map (· + 1)).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.succ.inj h)
  have hnodup_filt : (((List.range (n / 4).sqrt).map (· + 1)).filter
      (fun x => decide (pred x))).Nodup := hnodup_map.filter _
  rw [← List.toFinset_card_of_nodup hnodup_filt]
  refine Finset.card_bij (fun x _ => (x, (n - 4 * x * x).sqrt)) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hx
    rcases hx with ⟨⟨k, _, rfl⟩, hy_pos, _, heq⟩
    rw [mem_atkinSolutions4]
    refine ⟨by omega, by omega, ?_⟩
    linarith [sq (k + 1), sq ((n - 4 * (k + 1) * (k + 1)).sqrt)]
  · intro x₁ _ x₂ _ heq
    exact (Prod.mk.inj heq).1
  · rintro ⟨x, y⟩ hxy
    rw [mem_atkinSolutions4] at hxy
    rcases hxy with ⟨hx1, hy1, heq⟩
    have h4x : 4 * x * x + y * y = n := by linarith [sq x, sq y]
    have hrem : n - 4 * x * x = y * y := by omega
    have hsqrt : (n - 4 * x * x).sqrt = y := by rw [hrem]; exact Nat.sqrt_eq y
    have hx_le : x ≤ (n / 4).sqrt := by
      rw [Nat.le_sqrt]
      have : 4 * (x * x) ≤ n := by
        have : 4 * x * x = 4 * (x * x) := by ring
        omega
      omega
    have hy_le : y ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
    refine ⟨x, ?_, Prod.ext rfl hsqrt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨x - 1, by omega, by omega⟩, by rw [hsqrt]; omega, by rw [hsqrt]; exact hy_le,
      by rw [hsqrt]; exact h4x⟩

/-- **Fermat–Atkin Prime Uniqueness**: for any prime `p` with `p % 4 = 1`, there is
**exactly one** positive integer solution `(x, y)` to `4 * x^2 + y^2 = p`. -/
theorem atkin_4x2_add_y2_prime {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    (atkinSolutions4 p).card = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Existence from Fermat's two-squares theorem (`Nat.Prime.sq_add_sq`).
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hex : ∃ x y : ℕ, (x, y) ∈ atkinSolutions4 p := by
    have hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exfalso
        have h4 : (a ^ 2 + b ^ 2) % 4 = 0 := by
          obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u := ⟨a / 2, by omega⟩
          obtain ⟨v, rfl⟩ : ∃ v, b = 2 * v := ⟨b / 2, by omega⟩
          have : (2 * u) ^ 2 + (2 * v) ^ 2 = 4 * (u ^ 2 + v ^ 2) := by ring
          omega
        omega
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exfalso
        have h2 : (a ^ 2 + b ^ 2) % 4 = 2 := by
          obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u + 1 := ⟨a / 2, by omega⟩
          obtain ⟨v, rfl⟩ : ∃ v, b = 2 * v + 1 := ⟨b / 2, by omega⟩
          have : (2 * u + 1) ^ 2 + (2 * v + 1) ^ 2 = 4 * (u ^ 2 + u + v ^ 2 + v) + 2 := by ring
          omega
        omega
    rcases hpar with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · refine ⟨a / 2, b, mem_atkinSolutions4.mpr ⟨?_, by omega, ?_⟩⟩
      · by_contra h0
        have ha_zero : a = 0 := by omega
        rw [ha_zero, zero_pow (by decide), zero_add, sq] at hab
        have hb2 : 2 ≤ b := by nlinarith only [hab, hp.two_le]
        exact Nat.not_prime_mul (by omega) (by omega) (hab.symm ▸ hp)
      · have : 4 * (a / 2) ^ 2 = a ^ 2 := by
          obtain ⟨u, rfl⟩ : ∃ u, a = 2 * u := ⟨a / 2, by omega⟩
          simp; ring
        linarith
    · refine ⟨b / 2, a, mem_atkinSolutions4.mpr ⟨?_, by omega, ?_⟩⟩
      · by_contra h0
        have hb_zero : b = 0 := by omega
        rw [hb_zero, zero_pow (by decide), add_zero, sq] at hab
        have ha2 : 2 ≤ a := by nlinarith only [hab, hp.two_le]
        exact Nat.not_prime_mul (by omega) (by omega) (hab.symm ▸ hp)
      · have : 4 * (b / 2) ^ 2 = b ^ 2 := by
          obtain ⟨u, rfl⟩ : ∃ u, b = 2 * u := ⟨b / 2, by omega⟩
          simp; ring
        linarith
  -- Uniqueness via elementary Brahmagupta–Fibonacci identities!
  have huniq : ∀ p₁ p₂ : ℕ × ℕ,
      p₁ ∈ atkinSolutions4 p → p₂ ∈ atkinSolutions4 p → p₁ = p₂ := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h1 h2
    rw [mem_atkinSolutions4] at h1 h2
    rcases h1 with ⟨hx1, hy1, heq1⟩
    rcases h2 with ⟨hx2, hy2, heq2⟩
    set a₁ : ℤ := 2 * (x₁ : ℤ)
    set b₁ : ℤ := (y₁ : ℤ)
    set a₂ : ℤ := 2 * (x₂ : ℤ)
    set b₂ : ℤ := (y₂ : ℤ)
    have hsq1 : a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) := by
      have : a₁ ^ 2 + b₁ ^ 2 = ((4 * x₁ ^ 2 + y₁ ^ 2 : ℕ) : ℤ) := by push_cast [a₁, b₁]; ring
      rw [this, heq1]
    have hsq2 : a₂ ^ 2 + b₂ ^ 2 = (p : ℤ) := by
      have : a₂ ^ 2 + b₂ ^ 2 = ((4 * x₂ ^ 2 + y₂ ^ 2 : ℕ) : ℤ) := by push_cast [a₂, b₂]; ring
      rw [this, heq2]
    have hprod_dvd : (p : ℤ) ∣ (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by
      refine ⟨a₁ ^ 2 - a₂ ^ 2, ?_⟩
      have hdiff : (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) =
          a₁ ^ 2 * (a₂ ^ 2 + b₂ ^ 2) - (a₁ ^ 2 + b₁ ^ 2) * a₂ ^ 2 := by ring
      rw [hdiff, hsq1, hsq2]
      ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hprod_dvd with hdiv1 | hdiv2
    · -- Case 1: `p ∣ a₁ * b₂ - b₁ * a₂`. Brahmagupta forces `a₁ * b₂ - b₁ * a₂ = 0`.
      have hbf : (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2 = (p : ℤ) ^ 2 := by
        calc
          (a₁ * a₂ + b₁ * b₂) ^ 2 + (a₁ * b₂ - b₁ * a₂) ^ 2
              = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [hsq1, hsq2]; ring
      have hpos : 0 < a₁ * a₂ + b₁ * b₂ := by positivity
      have hlt : (a₁ * b₂ - b₁ * a₂) ^ 2 < (p : ℤ) ^ 2 := by nlinarith only [hbf, hpos]
      rcases hdiv1 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hk2 : 1 ≤ k ^ 2 := by
          rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h]
        have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by nlinarith only [hp_pos_z]
        have : (p : ℤ) ^ 2 ≤ ((p : ℤ) * k) ^ 2 := by
          have : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
          nlinarith only [this, hk2, hp2_pos]
        rw [← hk] at this
        linarith
      have heq_cross : a₁ * b₂ = b₁ * a₂ := by rw [hk0, mul_zero] at hk; linarith
      have hsq_eq : a₁ ^ 2 * (p : ℤ) = a₂ ^ 2 * (p : ℤ) := by
        have : a₁ ^ 2 * (a₂ ^ 2 + b₂ ^ 2) - (a₁ ^ 2 + b₁ ^ 2) * a₂ ^ 2 =
            (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by ring
        rw [hsq1, hsq2, heq_cross] at this
        linarith
      have ha_eq : a₁ ^ 2 = a₂ ^ 2 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hsq_eq
      have hx_eq : x₁ = x₂ := by
        have hpos1 : 0 ≤ a₁ := by positivity
        have hpos2 : 0 ≤ a₂ := by positivity
        have : a₁ = a₂ := by nlinarith only [ha_eq, hpos1, hpos2]
        omega
      subst hx_eq
      have hy_eq : y₁ = y₂ := by nlinarith only [heq1, heq2, hy1, hy2]
      subst hy_eq
      rfl
    · -- Case 2: `p ∣ a₁ * b₂ + b₁ * a₂`. Forces `a₁ = b₂`, impossible by parity (`a₁` even, `b₂` odd)!
      have hbf : (a₁ * b₂ + b₁ * a₂) ^ 2 + (a₁ * a₂ - b₁ * b₂) ^ 2 = (p : ℤ) ^ 2 := by
        calc
          (a₁ * b₂ + b₁ * a₂) ^ 2 + (a₁ * a₂ - b₁ * b₂) ^ 2
              = (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [hsq1, hsq2]; ring
      have hpos : 0 < a₁ * b₂ + b₁ * a₂ := by positivity
      rcases hdiv2 with ⟨k, hk⟩
      have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have hk1 : k = 1 := by
        have hk_pos : 1 ≤ k := by nlinarith only [hk, hpos, hp_pos_z]
        have hle_p : a₁ * b₂ + b₁ * a₂ ≤ (p : ℤ) := by nlinarith only [hbf, hpos, hp_pos_z]
        have hk_le : k ≤ 1 := by nlinarith only [hk, hle_p, hp_pos_z]
        omega
      have hsum_eq : a₁ * b₂ + b₁ * a₂ = (p : ℤ) := by rw [hk, hk1, mul_one]
      have hzero : a₁ * a₂ - b₁ * b₂ = 0 := by nlinarith only [hbf, hsum_eq]
      have hsq_eq : a₁ ^ 2 * (p : ℤ) = b₂ ^ 2 * (p : ℤ) := by
        have : a₁ ^ 2 * (a₂ ^ 2 + b₂ ^ 2) - (a₁ ^ 2 + b₁ ^ 2) * b₂ ^ 2 =
            (a₁ * a₂ - b₁ * b₂) * (a₁ * a₂ + b₁ * b₂) := by ring
        rw [hsq1, hsq2, hzero] at this
        linarith
      have ha_eq : a₁ ^ 2 = b₂ ^ 2 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hsq_eq
      have hpos1 : 0 ≤ a₁ := by positivity
      have hpos2 : 0 ≤ b₂ := by positivity
      have : a₁ = b₂ := by nlinarith only [ha_eq, hpos1, hpos2]
      -- Contradiction: `a₁ = 2 * x₁` is even, while `b₂ = y₂` is odd (since `4 * x₂^2 + y₂^2 = p` is odd).
      have hp_odd : p % 2 = 1 := by omega
      have hy2_odd : y₂ % 2 = 1 := by
        have : (4 * x₂ ^ 2 + y₂ ^ 2) % 2 = y₂ ^ 2 % 2 := by omega
        rw [heq2] at this
        have h01 : y₂ % 2 = 0 ∨ y₂ % 2 = 1 := by omega
        rcases h01 with h0 | h1
        · exfalso
          obtain ⟨u, rfl⟩ : ∃ u, y₂ = 2 * u := ⟨y₂ / 2, by omega⟩
          have : (2 * u) ^ 2 = 2 * (2 * u ^ 2) := by ring
          omega
        · exact h1
      omega
  obtain ⟨x, y, hxy⟩ := hex
  rw [Finset.card_eq_one]
  refine ⟨(x, y), ?_⟩
  ext q
  simp only [Finset.mem_singleton]
  exact ⟨fun hq => huniq q (x, y) hq hxy, fun hq => hq ▸ hxy⟩

/-! ### Gaussian-integer half-plane bijection for squarefree composites -/

/-- The finite set `H(k)` of Gaussian integers `z` with `z.norm = k`, `Even z.re`, and `0 < z.re`. -/
private def gaussHalfEven (k : ℕ) : Finset GaussianInt :=
  ((Finset.Icc (1 : ℤ) k) ×ˢ (Finset.Icc (-(k : ℤ)) k)).image (fun p => (⟨p.1, p.2⟩ : GaussianInt))
    |>.filter (fun z => z.norm = (k : ℤ) ∧ Even z.re ∧ 0 < z.re)

private lemma mem_gaussHalfEven {k : ℕ} {z : GaussianInt} :
    z ∈ gaussHalfEven k ↔ z.norm = (k : ℤ) ∧ Even z.re ∧ 0 < z.re := by
  simp only [gaussHalfEven, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, and_iff_right_iff_imp]
  rintro ⟨hnorm, _, hpos⟩
  have hsq : z.re * z.re + z.im * z.im = (k : ℤ) := by
    simpa [Zsqrtd.norm_def] using hnorm
  refine ⟨z.re, z.im, ⟨⟨by omega, by nlinarith only [hsq, hpos]⟩,
    ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩⟩, ?_⟩
  cases z; rfl

private lemma even_card_of_fixed_point_free_invol {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinvol : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [← hn]; exact ⟨0, rfl⟩
      · have hfa : f a ∈ s := hmem a ha
        have hne_a : f a ≠ a := hne a ha
        set s' := (s.erase a).erase (f a)
        have hs'_card : s'.card + 2 = s.card := by
          have h1 : f a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hfa⟩
          have hc1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
          have hc2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one h1
          omega
        have hmem' : ∀ x ∈ s', f x ∈ s' := by
          intro x hx
          have hx1 : x ≠ f a ∧ x ∈ s.erase a := Finset.mem_erase.mp hx
          have hx2 : x ≠ a ∧ x ∈ s := Finset.mem_erase.mp hx1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
          · intro hfx
            exact hx2.1 (by rw [← hinvol x hx2.2, hfx, hinvol a ha])
          · intro hfx
            exact hx1.1 (by rw [← hinvol x hx2.2, hfx])
        have heven' : Even s'.card := ih s'.card (by omega) s' hmem'
          (fun x hx => hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
        rcases heven' with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩

private lemma gaussHalfEven_card_eq_two_mul_atkin {n : ℕ} (hsq : Squarefree n) :
    (gaussHalfEven n).card = 2 * (atkinSolutions4 n).card := by
  have hcard :
      (gaussHalfEven n).card = ((Finset.univ : Finset Bool) ×ˢ atkinSolutions4 n).card := by
    symm
    refine Finset.card_bij
      (fun bp _ => (⟨2 * (bp.2.1 : ℤ), if bp.1 then (bp.2.2 : ℤ) else -(bp.2.2 : ℤ)⟩ : GaussianInt))
      ?_ ?_ ?_
    · rintro ⟨b, x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions4] at h
      rw [mem_gaussHalfEven]
      refine ⟨?_, ⟨(x : ℤ), by dsimp only; ring⟩, by dsimp only; omega⟩
      simp only [Zsqrtd.norm_def]
      split_ifs <;> · rw [← h.2.2]; push_cast; ring
    · rintro ⟨b₁, x₁, y₁⟩ h₁ ⟨b₂, x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions4] at h₁ h₂
      have hre := congrArg Zsqrtd.re heq
      have him := congrArg Zsqrtd.im heq
      dsimp only at hre him
      have hx : x₁ = x₂ := by omega
      cases b₁ <;> cases b₂ <;> simp at him
      · have hy : y₁ = y₂ := by omega
        subst hx hy; rfl
      · omega
      · omega
      · have hy : y₁ = y₂ := by omega
        subst hx hy; rfl
    · intro z hz
      rw [mem_gaussHalfEven] at hz
      rcases hz with ⟨hnorm, ⟨u, hu⟩, hpos⟩
      have hsqz : z.re * z.re + z.im * z.im = (n : ℤ) := by
        simpa [Zsqrtd.norm_def] using hnorm
      have him_ne : z.im ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsqz
        have hnsq : (z.re.natAbs) * (z.re.natAbs) = n := by
          have : ((z.re.natAbs * z.re.natAbs : ℕ) : ℤ) = (n : ℤ) := by
            push_cast; rw [← sq, sq_abs, sq, hsqz]
          exact Int.ofNat.inj this
        have h1 : IsUnit z.re.natAbs := hsq z.re.natAbs ⟨1, by linarith⟩
        have : z.re.natAbs = 1 := Nat.isUnit_iff.mp h1
        have hn1 : n = 1 := by nlinarith only [hnsq, this]
        omega
      have hx_pos : 1 ≤ u.natAbs := by omega
      have hy_pos : 1 ≤ z.im.natAbs := Int.natAbs_pos.mpr him_ne
      have heq_n : 4 * u.natAbs ^ 2 + z.im.natAbs ^ 2 = n := by
        have hcast : ((4 * u.natAbs ^ 2 + z.im.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast
          rw [sq_abs, sq_abs, ← hsqz, hu]
          ring
        exact Int.ofNat.inj hcast
      refine ⟨(decide (0 < z.im), u.natAbs, z.im.natAbs), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions4]
        exact ⟨hx_pos, hy_pos, heq_n⟩
      · ext
        · dsimp only
          have hu_eq : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg (by omega)
          omega
        · dsimp only
          by_cases hiz : 0 < z.im
          · simp only [decide_eq_true_eq, hiz, ↓reduceIte]
            exact Int.natAbs_of_nonneg (by omega)
          · simp only [decide_eq_true_eq, hiz, ↓reduceIte]
            have : z.im < 0 := by omega
            have := Int.ofNat_natAbs_of_nonpos (by omega : z.im ≤ 0)
            omega
  rw [hcard, Finset.card_product]
  simp

private lemma gaussHalfEven_card_even_of_odd {m : ℕ} (hm : m % 2 = 1) :
    Even (gaussHalfEven m).card := by
  refine even_card_of_fixed_point_free_invol (gaussHalfEven m) star ?_ ?_ ?_
  · intro z hz
    rw [mem_gaussHalfEven] at hz ⊢
    exact ⟨by rw [Zsqrtd.norm_conj]; exact hz.1, hz.2.1, hz.2.2⟩
  · intro z _
    exact star_star z
  · intro z hz heq
    rw [mem_gaussHalfEven] at hz
    have him := congrArg Zsqrtd.im heq
    simp at him
    have hz0 : z.im = 0 := by omega
    have hsq : z.re * z.re = (m : ℤ) := by
      have : z.re * z.re + z.im * z.im = (m : ℤ) := by simpa [Zsqrtd.norm_def] using hz.1
      rw [hz0] at this; linarith
    rcases hz.2.1 with ⟨u, hu⟩
    rw [hu] at hsq
    have : (2 : ℤ) ∣ (m : ℤ) := ⟨2 * u * u, by linarith⟩
    omega

/-- Normalize a Gaussian integer to have positive real part (flipping sign if `z.re < 0`). -/
private def posRe (z : GaussianInt) : GaussianInt :=
  if 0 < z.re then z else -z

private lemma posRe_norm (z : GaussianInt) : (posRe z).norm = z.norm := by
  unfold posRe; split_ifs
  · rfl
  · exact Zsqrtd.norm_neg z

private lemma posRe_even_re {z : GaussianInt} (h : Even z.re) : Even (posRe z).re := by
  unfold posRe
  split_ifs
  · exact h
  · rcases h with ⟨u, hu⟩
    exact ⟨-u, by simp [hu]⟩

private lemma posRe_pos_re {z : GaussianInt} (hne : z.re ≠ 0) : 0 < (posRe z).re := by
  unfold posRe
  split_ifs with h
  · exact h
  · simp; omega

private lemma posRe_eq_iff {z₁ z₂ : GaussianInt} (h1 : z₁.re ≠ 0) (h2 : z₂.re ≠ 0) :
    posRe z₁ = posRe z₂ ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  by_cases ha : 0 < z₁.re <;> by_cases hb : 0 < z₂.re <;> simp only [posRe, ha, hb, ↓reduceIte]
  · constructor
    · intro h; exact Or.inl h
    · rintro (rfl | rfl)
      · rfl
      · exfalso; simp at ha; omega
  · constructor
    · intro h; exact Or.inr h
    · rintro (rfl | rfl)
      · exfalso; exact hb ha
      · rfl
  · constructor
    · intro h; exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · rintro (rfl | rfl)
      · exfalso; exact ha hb
      · exact neg_neg z₂
  · constructor
    · intro h; exact Or.inl (neg_inj.mp h)
    · rintro (rfl | rfl)
      · rfl
      · exfalso; simp at ha; omega

private lemma gaussian_prime_of_norm_prime {π : GaussianInt} {p : ℕ}
    (hp : p.Prime) (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hnorm] at h1
    have : p = 1 := by omega
    exact hp.ne_one this
  · intro u v huv
    have hmul : u.norm.natAbs * v.norm.natAbs = p := by
      have h1 : (u.norm * v.norm).natAbs = p := by
        rw [← Zsqrtd.norm_mul, ← huv, hnorm]
        exact Int.natAbs_natCast p
      rwa [Int.natAbs_mul] at h1
    rcases (Nat.dvd_prime hp).mp ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
    · left
      exact Zsqrtd.norm_eq_one_iff.mp hu1
    · right
      have hv1 : v.norm.natAbs = 1 := by
        rw [hup] at hmul
        exact Nat.mul_left_cancel hp.pos (by rw [hmul, mul_one])
      exact Zsqrtd.norm_eq_one_iff.mp hv1

/-- **Atkin's Parity Theorem for Squarefree Composites**: for any squarefree composite
`n ≥ 2` with `n % 4 = 1`, the number of positive solutions `(x, y)` to `4 * x^2 + y^2 = n`
is **even**. -/
theorem atkin_4x2_add_y2_composite {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n) (hmod : n % 4 = 1)
    (hcomp : ¬n.Prime) :
    Even (atkinSolutions4 n).card := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hpm; omega
    have hm1 : m ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hpm
      exact hcomp (hpm ▸ hp)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hm0) hm1.symm
  have hpcop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm_dvd
    have hp2 : p * p ∣ n := by
      rcases hpm_dvd with ⟨c, hc⟩
      exact ⟨c, by rw [← hpm, hc]; ring⟩
    exact hp.not_isUnit (hsq p hp2)
  have hm_odd : m % 2 = 1 := by
    have hn_odd : n % 2 = 1 := by omega
    by_contra h
    have hm2_dvd : 2 ∣ m := by omega
    have hn2_dvd : 2 ∣ n := hm2_dvd.trans ⟨p, by linarith⟩
    omega
  have hp_odd : p % 2 = 1 := by
    have hn_odd : n % 2 = 1 := by omega
    by_contra h
    have hp2_dvd : 2 ∣ p := by omega
    have hn2_dvd : 2 ∣ n := hp2_dvd.trans hpn
    omega
  by_cases hp3 : p % 4 = 3
  · -- Case 1: `p ≡ 3 (mod 4)` forces zero solutions to `4 * x^2 + y^2 = n`.
    have hempty : atkinSolutions4 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      rw [mem_atkinSolutions4] at hxy
      have hcop : (2 * x).Coprime y := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set g := Nat.gcd (2 * x) y
        have hg2 : g ≠ 1 := hne
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * x) (by omega)
        have hq : g.minFac.Prime := Nat.minFac_prime hg2
        have hq_2x : g.minFac ∣ 2 * x := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
        have hq_y : g.minFac ∣ y := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
        have hq2_n : g.minFac * g.minFac ∣ n := by
          rw [← hxy.2.2]
          have h1 : g.minFac * g.minFac ∣ 4 * x ^ 2 := by
            rcases hq_2x with ⟨c, hc⟩
            refine ⟨c * c, ?_⟩
            have : 4 * x ^ 2 = (2 * x) * (2 * x) := by ring
            rw [this, hc]; ring
          have h2 : g.minFac * g.minFac ∣ y ^ 2 := by
            rcases hq_y with ⟨c, hc⟩
            refine ⟨c * c, ?_⟩
            rw [sq, hc]; ring
          exact dvd_add h1 h2
        exact hq.not_isUnit (hsq g.minFac hq2_n)
      have hsq_neg1 : IsSquare (-1 : ZMod n) :=
        ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (by linarith [hxy.2.2] : n = (2 * x) ^ 2 + y ^ 2) hcop
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
      exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp_mem hsq_neg1 hp3
    rw [hempty, Finset.card_empty]
    exact Even.zero
  · -- Case 2: `p ≡ 1 (mod 4)`. Biject `gaussHalfEven n ≃ Bool × gaussHalfEven m`!
    have hp1 : p % 4 = 1 := by omega
    have : Fact p.Prime := ⟨hp⟩
    -- Obtain `p = a^2 + b^2` with `a` even, `b` odd, `a > 0`, `b > 0`.
    obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y : ℕ, (x, y) ∈ atkinSolutions4 p := by
      have hc := atkin_4x2_add_y2_prime hp hp1
      have hpos : 0 < (atkinSolutions4 p).card := by rw [hc]; decide
      obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_pos.mp hpos
      exact ⟨x, y, hmem⟩
    rw [mem_atkinSolutions4] at hxy₀
    set a : ℤ := 2 * (x₀ : ℤ)
    set b : ℤ := (y₀ : ℤ)
    have ha_even : Even a := ⟨(x₀ : ℤ), by ring⟩
    have hb_odd : ¬Even b := by
      rintro ⟨t, ht⟩
      have h1 : (p : ℤ) = 4 * (x₀ : ℤ) ^ 2 + b ^ 2 := by
        have : ((4 * x₀ ^ 2 + y₀ ^ 2 : ℕ) : ℤ) = (p : ℤ) := congrArg Nat.cast hxy₀.2.2
        push_cast at this; linarith
      have : (p : ℤ) = 4 * ((x₀ : ℤ) ^ 2 + t ^ 2) := by rw [h1, ht]; ring
      omega
    set π₀ : GaussianInt := ⟨b, a⟩
    have hπ_norm : π₀.norm = (p : ℤ) := by
      simp only [π₀, Zsqrtd.norm_def]
      have : b * b + a * a = ((4 * x₀ ^ 2 + y₀ ^ 2 : ℕ) : ℤ) := by push_cast [a, b]; ring
      rw [hxy₀.2.2] at this
      linarith
    have hπ_prime : Prime π₀ := gaussian_prime_of_norm_prime hp hπ_norm
    have hπ_mul_star : π₀ * star π₀ = (p : GaussianInt) := by
      ext
      · simp only [π₀, Zsqrtd.re_mul, Zsqrtd.star_mk, Zsqrtd.natCast_val]
        have : b * b + a * a = ((4 * x₀ ^ 2 + y₀ ^ 2 : ℕ) : ℤ) := by push_cast [a, b]; ring
        rw [hxy₀.2.2] at this; linarith
      · simp [π₀, Zsqrtd.im_mul, Zsqrtd.star_mk, Zsqrtd.natCast_val]; ring
    have hπ_not_dvd_star : ¬π₀ ∣ star π₀ := by
      rintro ⟨u, hu⟩
      have hun : u.norm = 1 := by
        have h1 : (star π₀).norm = π₀.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
        rw [Zsqrtd.norm_conj, hπ_norm] at h1
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact mul_left_cancel₀ hp0 (by linarith)
      have husq : u.re * u.re + u.im * u.im = 1 := by simpa [Zsqrtd.norm_def] using hun
      have hre_u := congrArg Zsqrtd.re hu
      have him_u := congrArg Zsqrtd.im hu
      simp only [π₀, Zsqrtd.star_mk, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre_u him_u
      have hre_bnd : -1 ≤ u.re ∧ u.re ≤ 1 := by
        constructor <;> by_contra h <;> nlinarith only [husq, h]
      have him_bnd : -1 ≤ u.im ∧ u.im ≤ 1 := by
        constructor <;> by_contra h <;> nlinarith only [husq, h]
      have hcases : (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
          (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
        have hr : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by omega
        have hi : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by omega
        rcases hr with hr | hr | hr <;> rcases hi with hi | hi | hi <;>
          rw [hr, hi] at husq <;> omega
      rcases hcases with ⟨r1, i1⟩ | ⟨r1, i1⟩ | ⟨r1, i1⟩ | ⟨r1, i1⟩ <;>
        rw [r1, i1] at hre_u him_u
      · omega
      · omega
      · omega
      · exact hb_odd (by
          have : b = a := by linarith
          rwa [this])
    -- Key parity preservation: multiplying by `π₀` or `star π₀` preserves `Even re`!
    have hpar_mul : ∀ w : GaussianInt, Even w.re → Even (π₀ * w).re ∧ Even (star π₀ * w).re := by
      rintro w ⟨t, ht⟩
      constructor
      · refine ⟨b * t - (x₀ : ℤ) * w.im, ?_⟩
        simp only [π₀, Zsqrtd.re_mul, a]; rw [ht]; ring
      · refine ⟨b * t + (x₀ : ℤ) * w.im, ?_⟩
        simp only [π₀, Zsqrtd.star_mk, Zsqrtd.re_mul, a]; rw [ht]; ring
    have hre_ne_zero : ∀ z : GaussianInt, z.norm = (n : ℤ) → Even z.re → z.re ≠ 0 := by
      intro z hzn hze hz0
      have hsqz : z.im * z.im = (n : ℤ) := by
        have : z.re * z.re + z.im * z.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hzn
        rw [hz0] at this; linarith
      have hnsq : z.im.natAbs * z.im.natAbs = n := by
        have : ((z.im.natAbs * z.im.natAbs : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [← sq, sq_abs, sq, hsqz]
        exact Int.ofNat.inj this
      have h1 : IsUnit z.im.natAbs := hsq z.im.natAbs ⟨1, by linarith⟩
      have : z.im.natAbs = 1 := Nat.isUnit_iff.mp h1
      nlinarith only [hnsq, this, hn2]
    have hre_ne_zero_m : ∀ w : GaussianInt, w.norm = (m : ℤ) → Even w.re → w.re ≠ 0 := by
      intro w hwm hwe hw0
      have hsqw : w.im * w.im = (m : ℤ) := by
        have : w.re * w.re + w.im * w.im = (m : ℤ) := by simpa [Zsqrtd.norm_def] using hwm
        rw [hw0] at this; linarith
      have hmsq : w.im.natAbs * w.im.natAbs = m := by
        have : ((w.im.natAbs * w.im.natAbs : ℕ) : ℤ) = (m : ℤ) := by
          push_cast; rw [← sq, sq_abs, sq, hsqw]
        exact Int.ofNat.inj this
      have hsq_m : Squarefree m := by
        have hsq' : Squarefree (p * m) := by rwa [hpm]
        exact hsq'.of_mul_right
      have h1 : IsUnit w.im.natAbs := hsq_m w.im.natAbs ⟨1, by linarith⟩
      have : w.im.natAbs = 1 := Nat.isUnit_iff.mp h1
      nlinarith only [hmsq, this, hm2]
    -- Biject `Bool × gaussHalfEven m` with `gaussHalfEven n`.
    have hbij : (gaussHalfEven n).card = ((Finset.univ : Finset Bool) ×ˢ gaussHalfEven m).card := by
      symm
      refine Finset.card_bij
        (fun bw _ => posRe ((if bw.1 then star π₀ else π₀) * bw.2))
        ?_ ?_ ?_
      · rintro ⟨flag, w⟩ hw
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_gaussHalfEven] at hw
        rw [mem_gaussHalfEven]
        have hnorm : ((if flag then star π₀ else π₀) * w).norm = (n : ℤ) := by
          rw [Zsqrtd.norm_mul, hw.1]
          split_ifs
          · rw [Zsqrtd.norm_conj, hπ_norm]; exact_mod_cast hpm
          · rw [hπ_norm]; exact_mod_cast hpm
        have heven : Even ((if flag then star π₀ else π₀) * w).re := by
          split_ifs
          · exact (hpar_mul w hw.2.1).2
          · exact (hpar_mul w hw.2.1).1
        exact ⟨by rw [posRe_norm]; exact hnorm, posRe_even_re heven,
          posRe_pos_re (hre_ne_zero _ hnorm heven)⟩
      · rintro ⟨f₁, w₁⟩ h₁ ⟨f₂, w₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_gaussHalfEven] at h₁ h₂
        have hnorm1 : ((if f₁ then star π₀ else π₀) * w₁).norm = (n : ℤ) := by
          rw [Zsqrtd.norm_mul, h₁.1]; split_ifs <;> simp [Zsqrtd.norm_conj, hπ_norm, ← hpm]
        have hnorm2 : ((if f₂ then star π₀ else π₀) * w₂).norm = (n : ℤ) := by
          rw [Zsqrtd.norm_mul, h₂.1]; split_ifs <;> simp [Zsqrtd.norm_conj, hπ_norm, ← hpm]
        have heven1 : Even ((if f₁ then star π₀ else π₀) * w₁).re := by
          split_ifs; exact (hpar_mul w₁ h₁.2.1).2; exact (hpar_mul w₁ h₁.2.1).1
        have heven2 : Even ((if f₂ then star π₀ else π₀) * w₂).re := by
          split_ifs; exact (hpar_mul w₂ h₂.2.1).2; exact (hpar_mul w₂ h₂.2.1).1
        have hpm_eq := (posRe_eq_iff (hre_ne_zero _ hnorm1 heven1) (hre_ne_zero _ hnorm2 heven2)).mp heq
        have hπ_ne0 : π₀ ≠ 0 := by intro h0; rw [h0, Zsqrtd.norm_zero] at hπ_norm; omega
        have hπs_ne0 : star π₀ ≠ 0 := by intro h0; exact hπ_ne0 (by simpa using congrArg star h0)
        cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpm_eq
        · -- Both `false`: `π₀ * w₁ = ± π₀ * w₂`
          rcases hpm_eq with h | h
          · have hw := mul_left_cancel₀ hπ_ne0 h; subst hw; rfl
          · have hw : w₁ = -w₂ := mul_left_cancel₀ hπ_ne0 (by rw [h, mul_neg])
            have hre := congrArg Zsqrtd.re hw
            simp at hre; omega
        · -- `false` vs `true`: `π₀ * w₁ = ± star π₀ * w₂` → `π₀ ∣ w₂` → `p ∣ m`, contradiction!
          exfalso
          have hdvd : π₀ ∣ star π₀ * w₂ := by
            rcases hpm_eq with h | h
            · exact ⟨w₁, h.symm⟩
            · exact ⟨-w₁, by rw [mul_neg, h, neg_neg]⟩
          rcases hπ_prime.dvd_or_dvd hdvd with hbad | hπw2
          · exact hπ_not_dvd_star hbad
          · rcases hπw2 with ⟨q, hq⟩
            have hdiv_m : (p : ℤ) ∣ (m : ℤ) := by
              refine ⟨q.norm, ?_⟩
              rw [← h₂.1, hq, Zsqrtd.norm_mul, hπ_norm]
            have hpm_dvd : p ∣ m := Int.natCast_dvd_natCast.mp hdiv_m
            exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hpcop dvd_rfl hpm_dvd)
        · -- `true` vs `false`: symmetric!
          exfalso
          have hdvd : π₀ ∣ star π₀ * w₁ := by
            rcases hpm_eq with h | h
            · exact ⟨w₂, h⟩
            · exact ⟨-w₂, by rw [mul_neg, h]⟩
          rcases hπ_prime.dvd_or_dvd hdvd with hbad | hπw1
          · exact hπ_not_dvd_star hbad
          · rcases hπw1 with ⟨q, hq⟩
            have hdiv_m : (p : ℤ) ∣ (m : ℤ) := by
              refine ⟨q.norm, ?_⟩
              rw [← h₁.1, hq, Zsqrtd.norm_mul, hπ_norm]
            have hpm_dvd : p ∣ m := Int.natCast_dvd_natCast.mp hdiv_m
            exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hpcop dvd_rfl hpm_dvd)
        · -- Both `true`: `star π₀ * w₁ = ± star π₀ * w₂`
          rcases hpm_eq with h | h
          · have hw := mul_left_cancel₀ hπs_ne0 h; subst hw; rfl
          · have hw : w₁ = -w₂ := mul_left_cancel₀ hπs_ne0 (by rw [h, mul_neg])
            have hre := congrArg Zsqrtd.re hw
            simp at hre; omega
      · -- Surjectivity: every `z ∈ gaussHalfEven n` is divisible by `π₀` or `star π₀`.
        intro z hz
        rw [mem_gaussHalfEven] at hz
        have hzzs : z * star z = (n : GaussianInt) := by
          ext
          · simp only [Zsqrtd.re_mul, Zsqrtd.natCast_val]
            have : z.re * z.re + z.im * z.im = (n : ℤ) := by simpa [Zsqrtd.norm_def] using hz.1
            have hs : (star z).re = z.re ∧ (star z).im = -z.im := by simp
            rw [hs.1, hs.2]; linarith
          · simp [Zsqrtd.im_mul, Zsqrtd.natCast_val]; ring
        have hπ_dvd_n : π₀ ∣ (n : GaussianInt) := by
          have : (n : GaussianInt) = (p : GaussianInt) * (m : GaussianInt) := by
            rw [← hpm]; push_cast; rfl
          rw [this, ← hπ_mul_star]
          exact ⟨star π₀ * (m : GaussianInt), by ring⟩
        rw [← hzzs] at hπ_dvd_n
        rcases hπ_prime.dvd_or_dvd hπ_dvd_n with ⟨w, hw⟩ | ⟨w, hw⟩
        · -- `z = π₀ * w`
          have hwm : w.norm = (m : ℤ) := by
            have h1 : z.norm = π₀.norm * w.norm := by rw [hw, Zsqrtd.norm_mul]
            rw [hz.1, hπ_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            exact mul_left_cancel₀ hp0 (by rw [← h1]; exact_mod_cast hpm.symm)
          have hwe : Even w.re := by
            have hre := congrArg Zsqrtd.re hw
            simp only [π₀, Zsqrtd.re_mul, a] at hre
            rcases hz.2.1 with ⟨t, ht⟩
            have h2dvd : (2 : ℤ) ∣ b * w.re := ⟨t + (x₀ : ℤ) * w.im, by linarith⟩
            have hodd_b : b % 2 = 1 := by
              by_contra h
              exact hb_odd ⟨b / 2, by omega⟩
            have hmod0 : (b * w.re) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
            rw [Int.mul_emod, hodd_b] at hmod0
            exact ⟨w.re / 2, by omega⟩
          have hw_ne : w.re ≠ 0 := hre_ne_zero_m w hwm hwe
          refine ⟨(false, posRe w), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_gaussHalfEven]
            exact ⟨by rw [posRe_norm]; exact hwm, posRe_even_re hwe, posRe_pos_re hw_ne⟩
          · dsimp only
            have hpos_z : posRe z = z := by unfold posRe; simp [hz.2.2]
            rw [← hpos_z]
            apply (posRe_eq_iff
              (hre_ne_zero _ (by rw [Zsqrtd.norm_mul, hπ_norm, posRe_norm, hwm]; exact_mod_cast hpm)
                (hpar_mul (posRe w) (posRe_even_re hwe)).1)
              (by omega)).mpr
            unfold posRe
            split_ifs
            · exact Or.inl hw.symm
            · exact Or.inr (by rw [hw, mul_neg])
        · -- `star z = π₀ * w` → `z = star π₀ * star w`
          set w' := star w
          have hw' : z = star π₀ * w' := by
            have := congrArg star hw
            simpa [w', star_mul, mul_comm] using this
          have hwm : w'.norm = (m : ℤ) := by
            have h1 : z.norm = (star π₀).norm * w'.norm := by rw [hw', Zsqrtd.norm_mul]
            rw [hz.1, Zsqrtd.norm_conj, hπ_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            exact mul_left_cancel₀ hp0 (by rw [← h1]; exact_mod_cast hpm.symm)
          have hwe : Even w'.re := by
            have hre := congrArg Zsqrtd.re hw'
            simp only [π₀, Zsqrtd.star_mk, Zsqrtd.re_mul, a] at hre
            rcases hz.2.1 with ⟨t, ht⟩
            have h2dvd : (2 : ℤ) ∣ b * w'.re := ⟨t - (x₀ : ℤ) * w'.im, by linarith⟩
            have hodd_b : b % 2 = 1 := by
              by_contra h
              exact hb_odd ⟨b / 2, by omega⟩
            have hmod0 : (b * w'.re) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
            rw [Int.mul_emod, hodd_b] at hmod0
            exact ⟨w'.re / 2, by omega⟩
          have hw_ne : w'.re ≠ 0 := hre_ne_zero_m w' hwm hwe
          refine ⟨(true, posRe w'), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_gaussHalfEven]
            exact ⟨by rw [posRe_norm]; exact hwm, posRe_even_re hwe, posRe_pos_re hw_ne⟩
          · dsimp only
            have hpos_z : posRe z = z := by unfold posRe; simp [hz.2.2]
            rw [← hpos_z]
            apply (posRe_eq_iff
              (hre_ne_zero _
                (by rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ_norm, posRe_norm, hwm]; exact_mod_cast hpm)
                (hpar_mul (posRe w') (posRe_even_re hwe)).2)
              (by omega)).mpr
            unfold posRe
            split_ifs
            · exact Or.inl hw'.symm
            · exact Or.inr (by rw [hw', mul_neg])
    have hcard_n := gaussHalfEven_card_eq_two_mul_atkin hsq
    rw [Finset.card_product] at hbij
    simp only [Finset.card_univ, Fintype.card_bool] at hbij
    have heq_card : (atkinSolutions4 n).card = (gaussHalfEven m).card := by omega
    rw [heq_card]
    exact gaussHalfEven_card_even_of_odd hm_odd

/-- **Sieve of Atkin (2003) — Exact Quadratic-Form Parity Theorem**:
for any squarefree `n ≥ 2` with `n % 4 = 1`, `n` is prime **if and only if** the number of
positive integer solutions `(x, y)` to `4 * x^2 + y^2 = n` is **odd**. -/
theorem atkin_4x2_add_y2_iff {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n) (hmod : n % 4 = 1) :
    n.Prime ↔ Odd (atkinSolutions4 n).card := by
  constructor
  · intro hp
    rw [atkin_4x2_add_y2_prime hp hmod]
    exact odd_one
  · intro hodd
    by_contra hcomp
    have heven := atkin_4x2_add_y2_composite hn2 hsq hmod hcomp
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- **Wheel-60 Sieve of Atkin Specialization** (the exact modulus used by Atkin & Bernstein):
because `30 ≡ 2 (mod 4)` flips the mod-4 class on odd `j`, Atkin's sieve uses `60 = 2 * 30`,
splitting the 8 Wheel-30 strands into 16 Wheel-60 strands. On the 8 strands
`r ∈ {1, 13, 17, 29, 37, 41, 49, 53}`, every stone satisfies `(r + 60 * j) % 4 = 1`. -/
theorem atkin_wheel60_strands_iff {r j : ℕ}
    (hr : r ∈ ({1, 13, 17, 29, 37, 41, 49, 53} : Finset ℕ))
    (hN2 : 2 ≤ r + 60 * j)
    (hsq : Squarefree (r + 60 * j)) :
    (r + 60 * j).Prime ↔ Odd (atkinSolutions4 (r + 60 * j)).card := by
  have hmod : (r + 60 * j) % 4 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact atkin_4x2_add_y2_iff hN2 hsq hmod

/-- **Wheel-30 Sieve of Atkin Specialization** (corrected for parity of `j`):
on Wheel-30 strands, `(r + 30 * j) % 4 = 1` holds when `r ∈ {1, 13, 17, 29}` with `Even j`,
or when `r ∈ {7, 11, 19, 23}` with `Odd j`. -/
theorem atkin_wheel30_strands_iff {r j : ℕ}
    (hpar : (r ∈ ({1, 13, 17, 29} : Finset ℕ) ∧ Even j) ∨
            (r ∈ ({7, 11, 19, 23} : Finset ℕ) ∧ Odd j))
    (hN2 : 2 ≤ r + 30 * j)
    (hsq : Squarefree (r + 30 * j)) :
    (r + 30 * j).Prime ↔ Odd (atkinSolutions4 (r + 30 * j)).card := by
  have hmod : (r + 30 * j) % 4 = 1 := by
    rcases hpar with ⟨hr, ⟨k, rfl⟩⟩ | ⟨hr, ⟨k, rfl⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> omega
  exact atkin_4x2_add_y2_iff hN2 hsq hmod

/-! ## Concrete verified checks -/

/-- `13 = 4*1^2 + 3^2` and `29 = 4*1^2 + 5^2` each have exact solution count `1` (odd). -/
example : (atkinSolutions4 13).card = 1 ∧ (atkinSolutions4 29).card = 1 :=
  ⟨atkin_4x2_add_y2_prime (by norm_num) (by decide),
   atkin_4x2_add_y2_prime (by norm_num) (by decide)⟩

/-- `65 = 5 * 13` and `77 = 7 * 11` are squarefree composites `≡ 1 mod 4`, so both have
even Atkin solution count (`2` and `0` respectively). -/
example : Even (atkinSolutions4 65).card ∧ Even (atkinSolutions4 77).card := by
  have hsq65 : Squarefree 65 := by
    change Squarefree (5 * 13)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  have hsq77 : Squarefree 77 := by
    change Squarefree (7 * 11)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  exact ⟨atkin_4x2_add_y2_composite (by decide) hsq65 (by decide) (by norm_num),
         atkin_4x2_add_y2_composite (by decide) hsq77 (by decide) (by norm_num)⟩

end Primorial
