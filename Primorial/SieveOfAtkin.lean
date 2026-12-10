/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Primorial.NearestAndAtkin
import Primorial.AtkinForm2
import Primorial.AtkinForm3

/-!
# Complete Wheel-60 Sieve of Atkin

This module combines the three quadratic-form parity theorems of Atkin & Bernstein (2003):
- **Theorem 6.1** (`Primorial/NearestAndAtkin.lean`): `4x² + y² = n` on the 8 strands
  `r ∈ {1, 13, 17, 29, 37, 41, 49, 53}` (`n % 4 = 1`).
- **Theorem 6.2** (`Primorial/AtkinForm2.lean`): `3x² + y² = n` on the 4 strands
  `r ∈ {7, 19, 31, 43}` (`n % 12 = 7`).
- **Theorem 6.3** (`Primorial/AtkinForm3.lean`): `3x² - y² = n` (`x > y > 0`) on the 4 strands
  `r ∈ {11, 23, 47, 59}` (`n % 12 = 11`).

Together these partition **all 16 coprime Wheel-60 strands** (`φ(60) = 16`).

## Main Results

1. **`atkin_wheel60_complete_iff`**: For any squarefree `n ≥ 2` with `n.Coprime 60`,
   `n.Prime ↔ Odd (atkinSolutions n).card`.
2. **`atkin_prime_iff`**: Complete primality characterization for all `n : ℕ`.
3. **`sieveOfAtkin (L : ℕ) : List ℕ`**: The genuine, executable, bit-flipping Sieve of Atkin
   using an `Array Bool` table of size `L + 1`:
   - Phase 1: flip entries for `4x² + y² ≤ L` on `atkinStrands1`.
   - Phase 2: flip entries for `3x² + y² ≤ L` on `atkinStrands2`.
   - Phase 3: flip entries for `3x² - y² ≤ L` (`x > y > 0`) on `atkinStrands3`.
   - Phase 4: for each `q ≥ 7` with `q² ≤ L` whose bit is `true`, clear all multiples `k · q² ≤ L`.
   - Phase 5: emit seed primes `{2, 3, 5} ∩ [0..L]` followed by all surviving indices `7 ≤ n ≤ L`.
4. **Full machine-checked correctness**:
   - `sieveOfAtkin_mem_iff_prime`: `n ∈ sieveOfAtkin L ↔ n ≤ L ∧ n.Prime`
   - `sieveOfAtkin_sorted`: `(sieveOfAtkin L).Pairwise (· < ·)`
   - `sieveOfAtkin_nodup`: `(sieveOfAtkin L).Nodup`
   - `sieveOfAtkin_length`: `(sieveOfAtkin L).length = Nat.primeCounting L`
-/

namespace Primorial

/-! ## Section 1: Complete Wheel-60 Strand Partition & Unified Parity Theorem -/

/-- The 8 Wheel-60 strands governed by Atkin Form 1 (`4x² + y² = n`, `n % 4 = 1`). -/
def atkinStrands1 : Finset ℕ := {1, 13, 17, 29, 37, 41, 49, 53}

/-- The 4 Wheel-60 strands governed by Atkin Form 2 (`3x² + y² = n`, `n % 12 = 7`). -/
def atkinStrands2 : Finset ℕ := {7, 19, 31, 43}

/-- The 4 Wheel-60 strands governed by Atkin Form 3 (`3x² - y² = n`, `n % 12 = 11`). -/
def atkinStrands3 : Finset ℕ := {11, 23, 47, 59}

/-- All 16 coprime Wheel-60 strands (`φ(60) = 16`). -/
def wheel60Strands : Finset ℕ := atkinStrands1 ∪ atkinStrands2 ∪ atkinStrands3

/-- Fast computable membership predicates for the three Wheel-60 strand classes.
Expects `r < 60` (a mod-60 residue). -/
def isStrand1 (r : ℕ) : Bool :=
  r == 1 || r == 13 || r == 17 || r == 29 || r == 37 || r == 41 || r == 49 || r == 53

/-- Expects `r < 60` (a mod-60 residue). -/
def isStrand2 (r : ℕ) : Bool :=
  r == 7 || r == 19 || r == 31 || r == 43

/-- Expects `r < 60` (a mod-60 residue). -/
def isStrand3 (r : ℕ) : Bool :=
  r == 11 || r == 23 || r == 47 || r == 59

lemma isStrand1_eq_true_iff (r : ℕ) : isStrand1 r = true ↔ r ∈ atkinStrands1 := by
  simp only [isStrand1, atkinStrands1, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

lemma isStrand2_eq_true_iff (r : ℕ) : isStrand2 r = true ↔ r ∈ atkinStrands2 := by
  simp only [isStrand2, atkinStrands2, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

lemma isStrand3_eq_true_iff (r : ℕ) : isStrand3 r = true ↔ r ∈ atkinStrands3 := by
  simp only [isStrand3, atkinStrands3, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

private lemma wheel60Strands_fin_iff :
    ∀ r : Fin 60, r.val ∈ wheel60Strands ↔ r.val.Coprime 60 := by
  decide

/-- The 16 Wheel-60 strands are exact: `r < 60 ∧ r.Coprime 60 ↔ r ∈ wheel60Strands`. -/
lemma mem_wheel60Strands_iff (r : ℕ) :
    r ∈ wheel60Strands ↔ r < 60 ∧ r.Coprime 60 := by
  constructor
  · intro hr
    have hlt : r < 60 := by
      simp only [wheel60Strands, atkinStrands1, atkinStrands2, atkinStrands3,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hr
      omega
    exact ⟨hlt, (wheel60Strands_fin_iff ⟨r, hlt⟩).mp hr⟩
  · rintro ⟨hlt, hcop⟩
    exact (wheel60Strands_fin_iff ⟨r, hlt⟩).mpr hcop

/-- `n % 60 ∈ wheel60Strands` if and only if `n.Coprime 60`. -/
lemma mod_sixty_mem_wheel60Strands_iff (n : ℕ) :
    n % 60 ∈ wheel60Strands ↔ n.Coprime 60 := by
  rw [mem_wheel60Strands_iff]
  constructor
  · intro ⟨_, hcop⟩
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    exact hcop.gcd_eq_one
  · intro hcop
    refine ⟨Nat.mod_lt n (by decide), ?_⟩
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one

/-- Unified Atkin quadratic-form solution set selected by `n % 60`. -/
def atkinSolutions (n : ℕ) : Finset (ℕ × ℕ) :=
  if n % 60 ∈ atkinStrands1 then atkinSolutions4 n
  else if n % 60 ∈ atkinStrands2 then atkinSolutions3 n
  else if n % 60 ∈ atkinStrands3 then atkinSolutions3m n
  else ∅

lemma atkinStrands1_disj_2 {r : ℕ} (h1 : r ∈ atkinStrands1) (h2 : r ∈ atkinStrands2) : False := by
  simp only [atkinStrands1, atkinStrands2, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  omega

lemma atkinStrands1_disj_3 {r : ℕ} (h1 : r ∈ atkinStrands1) (h3 : r ∈ atkinStrands3) : False := by
  simp only [atkinStrands1, atkinStrands3, Finset.mem_insert, Finset.mem_singleton] at h1 h3
  omega

lemma atkinStrands2_disj_3 {r : ℕ} (h2 : r ∈ atkinStrands2) (h3 : r ∈ atkinStrands3) : False := by
  simp only [atkinStrands2, atkinStrands3, Finset.mem_insert, Finset.mem_singleton] at h2 h3
  omega

/-- **Complete Wheel-60 Sieve of Atkin Theorem (Theorems 6.1 + 6.2 + 6.3)**:
for EVERY squarefree `n ≥ 2` coprime to `60` (all 16 active Wheel-60 strands),
`n` is prime **if and only if** the quadratic form selected by `n % 60` has an **odd**
number of solutions. -/
theorem atkin_wheel60_complete_iff {n : ℕ} (hn2 : 2 ≤ n) (hcop : n.Coprime 60)
    (hsq : Squarefree n) :
    n.Prime ↔ Odd (atkinSolutions n).card := by
  have hmem : n % 60 ∈ wheel60Strands := (mod_sixty_mem_wheel60Strands_iff n).mpr hcop
  simp only [wheel60Strands, Finset.mem_union] at hmem
  rcases hmem with (h1 | h2) | h3
  · unfold atkinSolutions
    simp only [h1, ↓reduceIte]
    have h4 : n % 4 = 1 := by
      simp only [atkinStrands1, Finset.mem_insert, Finset.mem_singleton] at h1
      omega
    exact atkin_4x2_add_y2_iff hn2 hsq h4
  · unfold atkinSolutions
    have hn1 : n % 60 ∉ atkinStrands1 := fun h1 => atkinStrands1_disj_2 h1 h2
    simp only [hn1, h2, ↓reduceIte]
    have hodd : n % 2 = 1 := by
      simp only [atkinStrands2, Finset.mem_insert, Finset.mem_singleton] at h2; omega
    have h3 : n % 3 = 1 := by
      simp only [atkinStrands2, Finset.mem_insert, Finset.mem_singleton] at h2; omega
    exact atkin_3x2_add_y2_iff hn2 hsq hodd h3
  · unfold atkinSolutions
    have hn1 : n % 60 ∉ atkinStrands1 := fun h1 => atkinStrands1_disj_3 h1 h3
    have hn2' : n % 60 ∉ atkinStrands2 := fun h2 => atkinStrands2_disj_3 h2 h3
    simp only [hn1, hn2', h3, ↓reduceIte]
    have h12 : n % 12 = 11 := by
      simp only [atkinStrands3, Finset.mem_insert, Finset.mem_singleton] at h3; omega
    exact atkin_3x2_sub_y2_iff hn2 hsq h12

/-- For `n` coprime to `60` with `5 < n`, `n` is squarefree iff no prime `p ≥ 7` has `p² ∣ n`. -/
lemma squarefree_iff_no_prime_sq_dvd {n : ℕ} (hcop : n.Coprime 60) :
    Squarefree n ↔ ∀ p : ℕ, p.Prime → 7 ≤ p → ¬(p * p ∣ n) := by
  constructor
  · intro hsq p hp _ hdvd
    exact hp.not_isUnit (hsq p hdvd)
  · intro hno d hdvd
    by_contra hnu
    have hd2 : 2 ≤ d := by
      rcases eq_or_ne d 0 with rfl | hd0
      · simp at hdvd
        subst hdvd
        have : Nat.Coprime 0 60 := hcop
        rw [Nat.coprime_zero_left] at this
        omega
      · have hd1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
        omega
    set p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hp2n : p * p ∣ n := dvd_trans (mul_dvd_mul hpd hpd) hdvd
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hp2n
    have hp7 : 7 ≤ p := by
      have hne2 : p ≠ 2 := fun h => by
        have hd2' : 2 ∣ Nat.gcd n 60 := Nat.dvd_gcd (h ▸ hpn) (by decide)
        rw [hcop.gcd_eq_one] at hd2'; exact absurd hd2' (by decide)
      have hne3 : p ≠ 3 := fun h => by
        have hd3 : 3 ∣ Nat.gcd n 60 := Nat.dvd_gcd (h ▸ hpn) (by decide)
        rw [hcop.gcd_eq_one] at hd3; exact absurd hd3 (by decide)
      have hne5 : p ≠ 5 := fun h => by
        have hd5 : 5 ∣ Nat.gcd n 60 := Nat.dvd_gcd (h ▸ hpn) (by decide)
        rw [hcop.gcd_eq_one] at hd5; exact absurd hd5 (by decide)
      have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by norm_num)
      have hne6 : p ≠ 6 := fun h => absurd (h ▸ hp) (by norm_num)
      have := hp.two_le
      omega
    exact hno p hp hp7 hp2n

/-- **Complete Atkin Primality Characterization** (for every natural number `n`). -/
theorem atkin_prime_iff (n : ℕ) :
    n.Prime ↔
      n = 2 ∨ n = 3 ∨ n = 5 ∨
      (5 < n ∧ n.Coprime 60 ∧ Squarefree n ∧ Odd (atkinSolutions n).card) := by
  constructor
  · intro hp
    by_cases hle5 : n ≤ 5
    · have := hp.two_le
      have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by norm_num)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · right; right; right
      have hgt5 : 5 < n := by omega
      have hcop : n.Coprime 60 := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have hle := Nat.le_of_dvd (by decide) hdvd
        have h2 : ¬(n ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
        have h3 : ¬(n ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
        have h5 : ¬(n ∣ 5) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
        have h60 : (60 : ℕ) = 2 * 2 * 3 * 5 := by decide
        rw [h60] at hdvd
        rcases hp.dvd_mul.mp hdvd with h12 | h5'
        · rcases hp.dvd_mul.mp h12 with h4 | h3'
          · rcases hp.dvd_mul.mp h4 with h2' | h2'
            · exact h2 h2'
            · exact h2 h2'
          · exact h3 h3'
        · exact h5 h5'
      exact ⟨hgt5, hcop, hp.squarefree,
        (atkin_wheel60_complete_iff (by omega) hcop hp.squarefree).mp hp⟩
  · rintro (rfl | rfl | rfl | ⟨hgt5, hcop, hsq, hodd⟩)
    · norm_num
    · norm_num
    · norm_num
    · exact (atkin_wheel60_complete_iff (by omega) hcop hsq).mpr hodd

/-! ## Section 2: Executable Array-Based Sieve of Atkin -/

/-- Flip `arr[idx]` in place when `idx < arr.size`. -/
def toggleAt (arr : Array Bool) (idx : ℕ) : Array Bool :=
  if h : idx < arr.size then arr.set idx (!arr[idx]) else arr

/-- Clear `arr[idx]` to `false` when `idx < arr.size`. -/
def clearAt (arr : Array Bool) (idx : ℕ) : Array Bool :=
  if h : idx < arr.size then arr.set idx false else arr

/-- Tail-recursive integer-range fold over `start, start + 1, ..., start + count - 1`. -/
def foldRange {α : Type*} (start : ℕ) : ℕ → α → (ℕ → α → α) → α
  | 0, acc, _ => acc
  | k + 1, acc, f => foldRange (start + 1) k (f start acc) f

/-- 2D tail-recursive bit-flipping loop over `(x, y) ∈ [sx, sx+cx) × [sy, sy+cy)`. -/
def foldRange2DToggle (sx cx sy cy : ℕ) (arr : Array Bool)
    (pred : ℕ → ℕ → Bool) (idx : ℕ → ℕ → ℕ) : Array Bool :=
  foldRange sx cx arr (fun x a =>
    foldRange sy cy a (fun y a' => if pred x y then toggleAt a' (idx x y) else a'))

/-- Clear all positive multiples `k * step` (`k ≥ 1`) strictly below `arr.size`. -/
def clearMultiples (arr : Array Bool) (step : ℕ) : Array Bool :=
  if step = 0 then arr
  else foldRange 1 (arr.size / step) arr (fun k a => clearAt a (k * step))

/-- **Phases 1–3 of the Sieve of Atkin**: flip bits for all three quadratic forms
(`4x² + y²`, `3x² + y²`, `3x² - y²`) across the 16 coprime Wheel-60 strands. -/
def atkinFlipTable (L : ℕ) : Array Bool :=
  let arr0 : Array Bool := Array.replicate (L + 1) false
  let arr1 := foldRange2DToggle 1 (Nat.sqrt (L / 4)) 1 (Nat.sqrt L) arr0
    (fun x y => let v := 4 * x * x + y * y; decide (v ≤ L) && isStrand1 (v % 60))
    (fun x y => 4 * x * x + y * y)
  let arr2 := foldRange2DToggle 1 (Nat.sqrt (L / 3)) 1 (Nat.sqrt L) arr1
    (fun x y => let v := 3 * x * x + y * y; decide (v ≤ L) && isStrand2 (v % 60))
    (fun x y => 3 * x * x + y * y)
  foldRange2DToggle 1 (Nat.sqrt (L / 2)) 1 (Nat.sqrt (L / 2)) arr2
    (fun x y => decide (y < x) &&
      let v := 3 * x * x - y * y; decide (v ≤ L) && isStrand3 (v % 60))
    (fun x y => 3 * x * x - y * y)

/-- **Phases 1–4 of the Sieve of Atkin**: build the `Array Bool` primality table of size `L + 1`
for all integers `n` with `7 ≤ n ≤ L`:
1. Flip bits for `4x² + y² ≤ L` on `atkinStrands1`.
2. Flip bits for `3x² + y² ≤ L` on `atkinStrands2`.
3. Flip bits for `3x² - y² ≤ L` (`y < x`) on `atkinStrands3`.
4. For `q = 7 .. √L`, if `arr[q] = true`, clear all multiples `k · q² ≤ L`. -/
def atkinSieveTable (L : ℕ) : Array Bool :=
  let qMax := Nat.sqrt L
  foldRange 7 (qMax + 1 - 7) (atkinFlipTable L) (fun q a =>
    if h : q < a.size then
      if a[q] then clearMultiples a (q * q) else a
    else a)

/-- Collect all indices `7 ≤ i ≤ L` where `arr[i] = true` in strictly ascending order. -/
def collectTrueFrom7 (arr : Array Bool) (L : ℕ) : List ℕ :=
  let rec go (i : ℕ) (acc : List ℕ) : List ℕ :=
    if i < 7 then acc
    else
      let acc' := if h : i < arr.size then if arr[i] then i :: acc else acc else acc
      go (i - 1) acc'
  termination_by i
  go L []

/-- **The Complete Executable Wheel-60 Sieve of Atkin**:
returns the strictly sorted list of all primes `p ≤ L`. -/
def sieveOfAtkin (L : ℕ) : List ℕ :=
  ([2, 3, 5].filter (· ≤ L)) ++ collectTrueFrom7 (atkinSieveTable L) L

/-! ## Section 3: Generic Verification Lemmas for Array Toggling & Clearing -/

private lemma toggleAt_size (arr : Array Bool) (idx : ℕ) :
    (toggleAt arr idx).size = arr.size := by
  unfold toggleAt
  split_ifs with h
  · simp
  · rfl

private lemma toggleAt_getElem (arr : Array Bool) (idx n : ℕ) (hn : n < arr.size) :
    (toggleAt arr idx)[n]'(by rw [toggleAt_size]; exact hn) =
      if n = idx then !arr[n] else arr[n] := by
  by_cases h1 : idx < arr.size
  · by_cases h2 : n = idx
    · subst h2; simp [toggleAt, h1]
    · simp only [toggleAt, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact Array.getElem_set_ne h1 hn (Ne.symm h2)
  · by_cases h2 : n = idx
    · subst h2; exact absurd hn h1
    · simp [toggleAt, h1, h2]

private lemma clearAt_size (arr : Array Bool) (idx : ℕ) :
    (clearAt arr idx).size = arr.size := by
  unfold clearAt
  split_ifs with h
  · simp
  · rfl

private lemma clearAt_getElem (arr : Array Bool) (idx n : ℕ) (hn : n < arr.size) :
    (clearAt arr idx)[n]'(by rw [clearAt_size]; exact hn) =
      if n = idx then false else arr[n] := by
  by_cases h1 : idx < arr.size
  · by_cases h2 : n = idx
    · subst h2; simp [clearAt, h1]
    · simp only [clearAt, h1, h2, ↓reduceDIte, ↓reduceIte]
      exact Array.getElem_set_ne h1 hn (Ne.symm h2)
  · by_cases h2 : n = idx
    · subst h2; exact absurd hn h1
    · simp [clearAt, h1, h2]

private lemma xor_not_left (a b : Bool) : xor (!a) b = xor a (!b) := by
  cases a <;> cases b <;> rfl

private lemma xor_assoc_bool (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma decide_odd_add (a b : ℕ) :
    decide (Odd (a + b)) = xor (decide (Odd a)) (decide (Odd b)) := by
  by_cases ha : Odd a <;> by_cases hb : Odd b
  · have hnot : ¬Odd (a + b) := by
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩
      rw [Nat.not_odd_iff_even]; exact ⟨k + l + 1, by omega⟩
    simp [ha, hb, hnot]
  · have hodd : Odd (a + b) := by
      rw [Nat.not_odd_iff_even] at hb
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩
      exact ⟨k + l, by omega⟩
    simp [ha, hb, hodd]
  · have hodd : Odd (a + b) := by
      rw [Nat.not_odd_iff_even] at ha
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩
      exact ⟨k + l, by omega⟩
    simp [ha, hb, hodd]
  · have hnot : ¬Odd (a + b) := by
      rw [Nat.not_odd_iff_even] at ha hb
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩
      rw [Nat.not_odd_iff_even]; exact ⟨k + l, by omega⟩
    simp [ha, hb, hnot]

/-- Exact specification of a 1D `foldRange` toggling loop: every entry `arr[n]` is XORed
with the parity of the number of matching indices in `Finset.Ico start (start + count)`. -/
private lemma foldRange_toggle_spec (start count : ℕ) (arr : Array Bool)
    (pred : ℕ → Bool) (idx : ℕ → ℕ) :
    ∃ hsize : (foldRange start count arr
        (fun i a => if pred i then toggleAt a (idx i) else a)).size = arr.size,
    ∀ (n : ℕ) (hn : n < arr.size),
      (foldRange start count arr
        (fun i a => if pred i then toggleAt a (idx i) else a))[n]'(by rw [hsize]; exact hn) =
        xor arr[n] (decide (Odd ((Finset.Ico start (start + count)).filter
          (fun i => pred i = true ∧ idx i = n)).card)) := by
  induction count generalizing start arr with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    simp [foldRange]
  | succ k ih =>
    let arr' := if pred start then toggleAt arr (idx start) else arr
    have harr'_size : arr'.size = arr.size := by
      dsimp only [arr']; split_ifs
      · exact toggleAt_size arr (idx start)
      · rfl
    obtain ⟨hsize_ih, hget_ih⟩ := ih (start + 1) arr'
    have hsize_tot : (foldRange start (k + 1) arr
        (fun i a => if pred i then toggleAt a (idx i) else a)).size = arr.size := by
      show (foldRange (start + 1) k arr'
        (fun i a => if pred i then toggleAt a (idx i) else a)).size = arr.size
      rw [hsize_ih, harr'_size]
    refine ⟨hsize_tot, fun n hn => ?_⟩
    have hn' : n < arr'.size := by rw [harr'_size]; exact hn
    have hstep := hget_ih n hn'
    have hIco : Finset.Ico start (start + (k + 1)) =
        insert start (Finset.Ico (start + 1) (start + 1 + k)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : start ∉ Finset.Ico (start + 1) (start + 1 + k) := by
      simp [Finset.mem_Ico]
    have hcard_split :
        ((Finset.Ico start (start + (k + 1))).filter (fun i => pred i = true ∧ idx i = n)).card =
        (if pred start = true ∧ idx start = n then 1 else 0) +
        ((Finset.Ico (start + 1) (start + 1 + k)).filter (fun i => pred i = true ∧ idx i = n)).card := by
      rw [hIco, Finset.filter_insert]
      split_ifs with hcond
      · rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
        omega
      · simp
    have harr'_get : arr'[n]'hn' =
        if pred start = true ∧ idx start = n then !arr[n] else arr[n] := by
      dsimp only [arr']
      by_cases hp : pred start = true
      · simp only [hp, ↓reduceIte, true_and]
        rw [toggleAt_getElem arr (idx start) n hn]
        by_cases heq : n = idx start
        · simp [heq]
        · simp [heq, Ne.symm heq]
      · simp [hp]
    change (foldRange (start + 1) k arr'
        (fun i a => if pred i then toggleAt a (idx i) else a))[n]'(by rw [hsize_ih]; exact hn') = _
    rw [hstep, harr'_get, hcard_split, decide_odd_add]
    split_ifs with hcond
    · have h1 : decide (Odd (1 : ℕ)) = true := by decide
      rw [h1, xor_not_left]
      cases arr[n] <;> cases decide (Odd ((Finset.Ico (start + 1) (start + 1 + k)).filter
        (fun i => pred i = true ∧ idx i = n)).card) <;> rfl
    · have h0 : decide (Odd (0 : ℕ)) = false := by decide
      rw [h0]
      simp

/-- Exact specification of a 2D `foldRange2DToggle` loop: every entry `arr[n]` is XORed
with the parity of the number of matching `(x, y)` pairs in `Ico sx (sx+cx) ×ˢ Ico sy (sy+cy)`. -/
private lemma foldRange2DToggle_spec (sx cx sy cy : ℕ) (arr : Array Bool)
    (pred : ℕ → ℕ → Bool) (idx : ℕ → ℕ → ℕ) :
    ∃ hsize : (foldRange2DToggle sx cx sy cy arr pred idx).size = arr.size,
    ∀ (n : ℕ) (hn : n < arr.size),
      (foldRange2DToggle sx cx sy cy arr pred idx)[n]'(by rw [hsize]; exact hn) =
        xor arr[n] (decide (Odd (((Finset.Ico sx (sx + cx) ×ˢ Finset.Ico sy (sy + cy)).filter
          (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)).card))) := by
  unfold foldRange2DToggle
  induction cx generalizing sx arr with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    simp [foldRange]
  | succ k ih =>
    let arr' := foldRange sy cy arr (fun y a' => if pred sx y then toggleAt a' (idx sx y) else a')
    obtain ⟨hsize_row, hget_row⟩ := foldRange_toggle_spec sy cy arr (pred sx) (idx sx)
    obtain ⟨hsize_ih, hget_ih⟩ := ih (sx + 1) arr'
    have hsize_tot : (foldRange sx (k + 1) arr (fun x a =>
        foldRange sy cy a (fun y a' => if pred x y then toggleAt a' (idx x y) else a'))).size =
        arr.size := by
      show (foldRange (sx + 1) k arr' (fun x a =>
        foldRange sy cy a (fun y a' => if pred x y then toggleAt a' (idx x y) else a'))).size =
        arr.size
      rw [hsize_ih, hsize_row]
    refine ⟨hsize_tot, fun n hn => ?_⟩
    have hn' : n < arr'.size := by rw [hsize_row]; exact hn
    have hstep := hget_ih n hn'
    have hrow := hget_row n hn
    have hcard_split :
        ((Finset.Ico sx (sx + (k + 1)) ×ˢ Finset.Ico sy (sy + cy)).filter
          (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)).card =
        ((Finset.Ico sy (sy + cy)).filter (fun y => pred sx y = true ∧ idx sx y = n)).card +
        ((Finset.Ico (sx + 1) (sx + 1 + k) ×ˢ Finset.Ico sy (sy + cy)).filter
          (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)).card := by
      have hIco : Finset.Ico sx (sx + (k + 1)) =
          insert sx (Finset.Ico (sx + 1) (sx + 1 + k)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hdisj : Disjoint
          (((Finset.Ico sy (sy + cy)).image (fun y => (sx, y))).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n))
          ((Finset.Ico (sx + 1) (sx + 1 + k) ×ˢ Finset.Ico sy (sy + cy)).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
        rcases hp1.1 with ⟨y, _, rfl⟩
        omega
      have hunion :
          (Finset.Ico sx (sx + (k + 1)) ×ˢ Finset.Ico sy (sy + cy)).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n) =
          (((Finset.Ico sy (sy + cy)).image (fun y => (sx, y))).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)) ∪
          ((Finset.Ico (sx + 1) (sx + 1 + k) ×ˢ Finset.Ico sy (sy + cy)).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_union,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hx1, hx2⟩, hy⟩, hcond⟩
          by_cases hxeq : x = sx
          · left; exact ⟨⟨y, hy, hxeq.symm, rfl⟩, hcond⟩
          · right; exact ⟨⟨⟨by omega, by omega⟩, hy⟩, hcond⟩
        · rintro (⟨⟨y', hy', rfl, rfl⟩, hcond⟩ | ⟨⟨⟨hx1, hx2⟩, hy⟩, hcond⟩)
          · exact ⟨⟨⟨le_rfl, by omega⟩, hy'⟩, hcond⟩
          · exact ⟨⟨⟨by omega, by omega⟩, hy⟩, hcond⟩
      have himg_card :
          (((Finset.Ico sy (sy + cy)).image (fun y => (sx, y))).filter
            (fun p => pred p.1 p.2 = true ∧ idx p.1 p.2 = n)).card =
          ((Finset.Ico sy (sy + cy)).filter (fun y => pred sx y = true ∧ idx sx y = n)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_image] at hp ⊢
          rcases hp.1 with ⟨y, hy, rfl⟩
          exact ⟨hy, hp.2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_filter, Finset.mem_image] at hp₁ hp₂
          rcases hp₁.1 with ⟨y₁, _, rfl⟩
          rcases hp₂.1 with ⟨y₂, _, rfl⟩
          dsimp only at heq; subst heq; rfl
        · intro y hy
          simp only [Finset.mem_filter] at hy
          refine ⟨(sx, y), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, himg_card]
    change (foldRange (sx + 1) k arr' (fun x a =>
        foldRange sy cy a (fun y a' => if pred x y then toggleAt a' (idx x y) else a')))[n]'(by
      rw [hsize_ih]; exact hn') = _
    rw [hstep, hrow, hcard_split, decide_odd_add, xor_assoc_bool]

/-- Exact specification of `foldRange` clearing loop. -/
private lemma foldRange_clear_spec (start count : ℕ) (arr : Array Bool) (idx : ℕ → ℕ) :
    ∃ hsize : (foldRange start count arr (fun i a => clearAt a (idx i))).size = arr.size,
    ∀ (n : ℕ) (hn : n < arr.size),
      (foldRange start count arr (fun i a => clearAt a (idx i)))[n]'(by rw [hsize]; exact hn) = true ↔
        arr[n] = true ∧ ∀ i, start ≤ i → i < start + count → idx i ≠ n := by
  induction count generalizing start arr with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    simp only [foldRange, Nat.add_zero]
    constructor
    · intro h; exact ⟨h, fun i h1 h2 => by omega⟩
    · exact fun h => h.1
  | succ k ih =>
    let arr' := clearAt arr (idx start)
    have harr'_size : arr'.size = arr.size := clearAt_size arr (idx start)
    obtain ⟨hsize_ih, hget_ih⟩ := ih (start + 1) arr'
    have hsize_tot : (foldRange start (k + 1) arr (fun i a => clearAt a (idx i))).size =
        arr.size := by
      show (foldRange (start + 1) k arr' (fun i a => clearAt a (idx i))).size = arr.size
      rw [hsize_ih, harr'_size]
    refine ⟨hsize_tot, fun n hn => ?_⟩
    have hn' : n < arr'.size := by rw [harr'_size]; exact hn
    have hstep := hget_ih n hn'
    have hclr := clearAt_getElem arr (idx start) n hn
    change (foldRange (start + 1) k arr' (fun i a => clearAt a (idx i)))[n]'(by
      rw [hsize_ih]; exact hn') = true ↔ _
    rw [hstep, hclr]
    by_cases heq : n = idx start
    · simp only [heq, ↓reduceIte, Bool.false_eq_true, false_and, false_iff, not_and, not_forall,
        Classical.not_not]
      intro _
      exact ⟨start, le_rfl, by omega, rfl⟩
    · simp only [heq, ↓reduceIte]
      constructor
      · rintro ⟨ha, hall⟩
        refine ⟨ha, fun i h1 h2 => ?_⟩
        by_cases his : i = start
        · subst his; exact Ne.symm heq
        · exact hall i (by omega) (by omega)
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun i h1 h2 => hall i (by omega) (by omega)⟩

/-- Exact specification of `clearMultiples`: for `step > 0` and `0 < n < arr.size`,
`arr[n]` stays `true` iff it was `true` and `¬(step ∣ n)`. -/
private lemma clearMultiples_spec (arr : Array Bool) {step : ℕ} (hstep : 0 < step) :
    ∃ hsize : (clearMultiples arr step).size = arr.size,
    ∀ (n : ℕ), 0 < n → ∀ (hn : n < arr.size),
      (clearMultiples arr step)[n]'(by rw [hsize]; exact hn) = true ↔
        arr[n] = true ∧ ¬(step ∣ n) := by
  have hstep_ne : step ≠ 0 := Nat.pos_iff_ne_zero.mp hstep
  obtain ⟨hsize, hget⟩ := foldRange_clear_spec 1 (arr.size / step) arr (fun k => k * step)
  have hdef : clearMultiples arr step =
      foldRange 1 (arr.size / step) arr (fun k a => clearAt a (k * step)) := by
    unfold clearMultiples; simp [hstep_ne]
  refine ⟨by rw [hdef]; exact hsize, fun n hn0 hn => ?_⟩
  have h1 := hget n hn
  have hget_eq : (clearMultiples arr step)[n]'(by rw [hdef, hsize]; exact hn) =
      (foldRange 1 (arr.size / step) arr (fun k a => clearAt a (k * step)))[n]'(by
        rw [hsize]; exact hn) := by
    simp only [hdef]
  rw [hget_eq, h1]
  have hiff : (∀ i, 1 ≤ i → i < 1 + arr.size / step → i * step ≠ n) ↔ ¬(step ∣ n) := by
    constructor
    · intro hall hdvd
      rcases hdvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hk; omega
        · omega
      have hk_lt : k < 1 + arr.size / step := by
        have hle : k ≤ arr.size / step := by
          rw [Nat.le_div_iff_mul_le hstep]
          rw [mul_comm, ← hk]; exact le_of_lt hn
        omega
      exact hall k hk1 hk_lt (by rw [mul_comm, hk])
    · intro hndvd i _ _ heq
      exact hndvd ⟨i, by rw [mul_comm]; exact heq.symm⟩
  rw [hiff]

/-! ## Section 4: Correctness Proof of `atkinSieveTable` and `sieveOfAtkin` -/

/-- Phase 1–3 exactness: after the three quadratic-form bit-flipping loops,
for every `n ≤ L`, `(atkinFlipTable L)[n] = true ↔ n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card`. -/
private lemma atkin_flip_phases_spec (L : ℕ) :
    ∃ hsize : (atkinFlipTable L).size = L + 1,
    ∀ (n : ℕ) (hn : n ≤ L),
      (atkinFlipTable L)[n]'(by rw [hsize]; omega) = true ↔
        n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card := by
  unfold atkinFlipTable
  dsimp only
  set arr0 : Array Bool := Array.replicate (L + 1) false
  have hs0 : arr0.size = L + 1 := Array.size_replicate
  obtain ⟨hs1, hg1⟩ := foldRange2DToggle_spec 1 (Nat.sqrt (L / 4)) 1 (Nat.sqrt L) arr0
    (fun x y => let v := 4 * x * x + y * y; decide (v ≤ L) && isStrand1 (v % 60))
    (fun x y => 4 * x * x + y * y)
  set arr1 := foldRange2DToggle 1 (Nat.sqrt (L / 4)) 1 (Nat.sqrt L) arr0
    (fun x y => let v := 4 * x * x + y * y; decide (v ≤ L) && isStrand1 (v % 60))
    (fun x y => 4 * x * x + y * y)
  obtain ⟨hs2, hg2⟩ := foldRange2DToggle_spec 1 (Nat.sqrt (L / 3)) 1 (Nat.sqrt L) arr1
    (fun x y => let v := 3 * x * x + y * y; decide (v ≤ L) && isStrand2 (v % 60))
    (fun x y => 3 * x * x + y * y)
  set arr2 := foldRange2DToggle 1 (Nat.sqrt (L / 3)) 1 (Nat.sqrt L) arr1
    (fun x y => let v := 3 * x * x + y * y; decide (v ≤ L) && isStrand2 (v % 60))
    (fun x y => 3 * x * x + y * y)
  obtain ⟨hs3, hg3⟩ := foldRange2DToggle_spec 1 (Nat.sqrt (L / 2)) 1 (Nat.sqrt (L / 2)) arr2
    (fun x y => decide (y < x) &&
      let v := 3 * x * x - y * y; decide (v ≤ L) && isStrand3 (v % 60))
    (fun x y => 3 * x * x - y * y)
  set arr3 := foldRange2DToggle 1 (Nat.sqrt (L / 2)) 1 (Nat.sqrt (L / 2)) arr2
    (fun x y => decide (y < x) &&
      let v := 3 * x * x - y * y; decide (v ≤ L) && isStrand3 (v % 60))
    (fun x y => 3 * x * x - y * y)
  have hsize : arr3.size = L + 1 := by rw [hs3, hs2, hs1, hs0]
  refine ⟨hsize, fun n hn => ?_⟩
  have hn0 : n < arr0.size := by rw [hs0]; omega
  have hn1 : n < arr1.size := by rw [hs1]; exact hn0
  have hn2 : n < arr2.size := by rw [hs2]; exact hn1
  have hval3 := hg3 n hn2
  have hval2 := hg2 n hn1
  have hval1 := hg1 n hn0
  have hval0 : arr0[n]'hn0 = false := by simp [arr0]
  -- Match each 2D filter set to `atkinSolutions4 n`, `atkinSolutions3 n`, `atkinSolutions3m n`
  have hset1 :
      (Finset.Ico 1 (1 + Nat.sqrt (L / 4)) ×ˢ Finset.Ico 1 (1 + Nat.sqrt L)).filter
        (fun p => (decide (4 * p.1 * p.1 + p.2 * p.2 ≤ L) &&
          isStrand1 ((4 * p.1 * p.1 + p.2 * p.2) % 60)) = true ∧
          4 * p.1 * p.1 + p.2 * p.2 = n) =
      if n % 60 ∈ atkinStrands1 then atkinSolutions4 n else ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq, isStrand1_eq_true_iff]
    split_ifs with hstr
    · simp only [atkinSolutions4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, ⟨_, _⟩, heq⟩
        have hsq : 4 * x ^ 2 + y ^ 2 = n := by linarith [sq x, sq y]
        have hxle : x ≤ n / 2 + 1 := by
          have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x; omega
        have hyle : y ≤ n := by
          have : y ≤ y ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) y; omega
        exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, hyle⟩⟩, hsq⟩
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hsq⟩
        have heq : 4 * x * x + y * y = n := by linarith [sq x, sq y]
        have hx_le : x ≤ Nat.sqrt (L / 4) := by
          rw [Nat.le_sqrt]
          have h4x : 4 * (x * x) ≤ L := by
            have : 4 * x * x = 4 * (x * x) := by ring
            omega
          omega
        have hy_le : y ≤ Nat.sqrt L := by
          rw [Nat.le_sqrt]; omega
        exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, ⟨by omega, by rw [heq]; exact hstr⟩, heq⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨_, hmem⟩, heq⟩
      rw [heq] at hmem
      exact hstr hmem
  have hset2 :
      (Finset.Ico 1 (1 + Nat.sqrt (L / 3)) ×ˢ Finset.Ico 1 (1 + Nat.sqrt L)).filter
        (fun p => (decide (3 * p.1 * p.1 + p.2 * p.2 ≤ L) &&
          isStrand2 ((3 * p.1 * p.1 + p.2 * p.2) % 60)) = true ∧
          3 * p.1 * p.1 + p.2 * p.2 = n) =
      if n % 60 ∈ atkinStrands2 then atkinSolutions3 n else ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq, isStrand2_eq_true_iff]
    split_ifs with hstr
    · simp only [atkinSolutions3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, ⟨_, _⟩, heq⟩
        have hsq : 3 * x ^ 2 + y ^ 2 = n := by linarith [sq x, sq y]
        have hxle : x ≤ n / 2 + 1 := by
          have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x; omega
        have hyle : y ≤ n := by
          have : y ≤ y ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) y; omega
        exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, hyle⟩⟩, hsq⟩
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hsq⟩
        have heq : 3 * x * x + y * y = n := by linarith [sq x, sq y]
        have hx_le : x ≤ Nat.sqrt (L / 3) := by
          rw [Nat.le_sqrt]
          have h3x : 3 * (x * x) ≤ L := by
            have : 3 * x * x = 3 * (x * x) := by ring
            omega
          omega
        have hy_le : y ≤ Nat.sqrt L := by
          rw [Nat.le_sqrt]; omega
        exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, ⟨by omega, by rw [heq]; exact hstr⟩, heq⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨_, hmem⟩, heq⟩
      rw [heq] at hmem
      exact hstr hmem
  have hset3 :
      (Finset.Ico 1 (1 + Nat.sqrt (L / 2)) ×ˢ Finset.Ico 1 (1 + Nat.sqrt (L / 2))).filter
        (fun p => (decide (p.2 < p.1) &&
          (decide (3 * p.1 * p.1 - p.2 * p.2 ≤ L) &&
            isStrand3 ((3 * p.1 * p.1 - p.2 * p.2) % 60))) = true ∧
          3 * p.1 * p.1 - p.2 * p.2 = n) =
      if n % 60 ∈ atkinStrands3 then atkinSolutions3m n else ∅ := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq, isStrand3_eq_true_iff]
    split_ifs with hstr
    · simp only [atkinSolutions3m, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, ⟨hylt, _, _⟩, heq⟩
        have hyle : y * y ≤ x * x := Nat.mul_le_mul (le_of_lt hylt) (le_of_lt hylt)
        have h3eq : 3 * x * x = 3 * (x * x) := by ring
        have hsq : 3 * x ^ 2 = n + y ^ 2 := by
          have : 3 * x * x = n + y * y := by omega
          linarith [sq x, sq y]
        have hx2 : 2 * x ^ 2 ≤ n := by
          have : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (le_of_lt hylt) 2; omega
        have hxle : x ≤ n := by
          have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x; omega
        exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, by omega⟩⟩, hylt, hsq⟩
      · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hylt, hsq⟩
        have hyle : y * y ≤ x * x := Nat.mul_le_mul (le_of_lt hylt) (le_of_lt hylt)
        have h3eq : 3 * x * x = 3 * (x * x) := by ring
        have h3n : 3 * x * x = n + y * y := by linarith [sq x, sq y]
        have heq : 3 * x * x - y * y = n := by omega
        have hx_le : x ≤ Nat.sqrt (L / 2) := by
          rw [Nat.le_sqrt]
          have : 2 * (x * x) ≤ L := by omega
          omega
        have hy_le : y ≤ Nat.sqrt (L / 2) := by omega
        exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩,
          ⟨hylt, by omega, by rw [heq]; exact hstr⟩, heq⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, ⟨_, _, hmem⟩, heq⟩
      rw [heq] at hmem
      exact hstr hmem
  have hnot0 : decide (Odd (0 : ℕ)) = false := by decide
  rw [hval3, hval2, hval1, hval0, hset1, hset2, hset3]
  by_cases h1 : n % 60 ∈ atkinStrands1
  · have hn2' : n % 60 ∉ atkinStrands2 := fun h2 => atkinStrands1_disj_2 h1 h2
    have hn3' : n % 60 ∉ atkinStrands3 := fun h3 => atkinStrands1_disj_3 h1 h3
    have hmem : n % 60 ∈ wheel60Strands := by
      simp only [wheel60Strands, Finset.mem_union]; left; left; exact h1
    simp only [h1, hn2', hn3', hmem, ↓reduceIte, Finset.card_empty, hnot0, Bool.false_xor,
      Bool.xor_false, decide_eq_true_eq, true_and, atkinSolutions]
  · by_cases h2 : n % 60 ∈ atkinStrands2
    · have hn3' : n % 60 ∉ atkinStrands3 := fun h3 => atkinStrands2_disj_3 h2 h3
      have hmem : n % 60 ∈ wheel60Strands := by
        simp only [wheel60Strands, Finset.mem_union]; left; right; exact h2
      simp only [h1, h2, hn3', hmem, ↓reduceIte, Finset.card_empty, hnot0, Bool.false_xor,
        Bool.xor_false, decide_eq_true_eq, true_and, atkinSolutions]
    · by_cases h3 : n % 60 ∈ atkinStrands3
      · have hmem : n % 60 ∈ wheel60Strands := by
          simp only [wheel60Strands, Finset.mem_union]; right; exact h3
        simp only [h1, h2, h3, hmem, ↓reduceIte, Finset.card_empty, hnot0, Bool.false_xor,
          Bool.xor_false, decide_eq_true_eq, true_and, atkinSolutions]
      · have hnmem : n % 60 ∉ wheel60Strands := by
          intro hm
          simp only [wheel60Strands, Finset.mem_union] at hm
          rcases hm with (hm | hm) | hm
          · exact h1 hm
          · exact h2 hm
          · exact h3 hm
        simp only [h1, h2, h3, hnmem, ↓reduceIte, Finset.card_empty, hnot0, Bool.xor_false,
          Bool.false_eq_true, false_and]

/-- Helper: `atkinSolutions 1 = ∅` (so `n = 1` never gets marked `true` by Phase 1–3). -/
private lemma atkinSolutions_one : atkinSolutions 1 = ∅ := by
  have h1 : (1 : ℕ) % 60 ∈ atkinStrands1 := by simp [atkinStrands1]
  unfold atkinSolutions
  simp only [h1, ↓reduceIte]
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hxy
  simp only [atkinSolutions4, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
  have hx1 : 1 ≤ x ^ 2 := by nlinarith only [hxy.1.1.1]
  have hy1 : 1 ≤ y ^ 2 := by nlinarith only [hxy.1.2.1]
  omega

/-- Inductive invariant of Phase 4 (square-multiple elimination). -/
private lemma atkin_elim_loop_spec (L start count : ℕ) (arr : Array Bool)
    (hstart : 7 ≤ start) (hsize : arr.size = L + 1)
    (hinv : ∀ (n : ℕ) (hn : n ≤ L),
      arr[n]'(by rw [hsize]; omega) = true ↔
        n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card ∧
        ∀ p : ℕ, p.Prime → 7 ≤ p → p < start → ¬(p * p ∣ n)) :
    ∃ hsize' : (foldRange start count arr (fun q a =>
        if h : q < a.size then if a[q] then clearMultiples a (q * q) else a else a)).size = L + 1,
    ∀ (n : ℕ) (hn : n ≤ L),
      (foldRange start count arr (fun q a =>
        if h : q < a.size then if a[q] then clearMultiples a (q * q) else a else a))[n]'(by
          rw [hsize']; omega) = true ↔
        n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card ∧
        ∀ p : ℕ, p.Prime → 7 ≤ p → p < start + count → ¬(p * p ∣ n) := by
  induction count generalizing start arr with
  | zero =>
    refine ⟨hsize, fun n hn => ?_⟩
    simpa [foldRange] using hinv n hn
  | succ k ih =>
    let stepFn : ℕ → Array Bool → Array Bool :=
      fun q a => if h : q < a.size then if a[q] then clearMultiples a (q * q) else a else a
    let arr' := stepFn start arr
    have hstep_spec : ∃ hs' : arr'.size = L + 1,
        ∀ (n : ℕ) (hn : n ≤ L),
          arr'[n]'(by rw [hs']; omega) = true ↔
            n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card ∧
            ∀ p : ℕ, p.Prime → 7 ≤ p → p < start + 1 → ¬(p * p ∣ n) := by
      by_cases hq_le : start ≤ L
      · have hq_lt : start < arr.size := by rw [hsize]; omega
        by_cases hq_prime : start.Prime
        · -- `start` is a prime ≥ 7 and ≤ L, so `arr[start] = true`!
          have hq_true : arr[start]'hq_lt = true := by
            rw [hinv start hq_le]
            have hcop : start.Coprime 60 := by
              rw [hq_prime.coprime_iff_not_dvd]
              intro hdvd
              have h60 : (60 : ℕ) = 2 * 2 * 3 * 5 := by decide
              rw [h60] at hdvd
              rcases hq_prime.dvd_mul.mp hdvd with h12 | h5
              · rcases hq_prime.dvd_mul.mp h12 with h4 | h3
                · rcases hq_prime.dvd_mul.mp h4 with h2 | h2
                  · have := Nat.le_of_dvd (by decide) h2; omega
                  · have := Nat.le_of_dvd (by decide) h2; omega
                · have := Nat.le_of_dvd (by decide) h3; omega
              · have := Nat.le_of_dvd (by decide) h5; omega
            refine ⟨(mod_sixty_mem_wheel60Strands_iff start).mpr hcop,
              (atkin_wheel60_complete_iff (by omega) hcop hq_prime.squarefree).mp hq_prime, ?_⟩
            intro p hp _ _ hdvd
            exact hp.not_isUnit (hq_prime.squarefree p hdvd)
          have harr'_eq : arr' = clearMultiples arr (start * start) := by
            dsimp only [arr', stepFn]; simp [hq_lt, hq_true]
          have hq2_pos : 0 < start * start := by nlinarith only [hstart]
          obtain ⟨hclr_sz, hclr_get⟩ := clearMultiples_spec arr hq2_pos
          have hs' : arr'.size = L + 1 := by rw [harr'_eq, hclr_sz, hsize]
          refine ⟨hs', fun n hn => ?_⟩
          by_cases hn0 : n = 0
          · subst hn0
            have h0_false : arr[0]'(by rw [hsize]; omega) = false := by
              by_contra h
              have ht : arr[0]'(by rw [hsize]; omega) = true := by revert h; cases arr[0] <;> decide
              have hmem0 := ((hinv 0 hn).mp ht).1
              have hcop0 := (mod_sixty_mem_wheel60Strands_iff 0).mp hmem0
              rw [Nat.coprime_zero_left] at hcop0; omega
            have hclr0_not_true : arr'[0]'(by rw [hs']; omega) ≠ true := by
              intro ht
              have hne0 : start * start ≠ 0 := Nat.pos_iff_ne_zero.mp hq2_pos
              have hdef : arr' = foldRange 1 (arr.size / (start * start)) arr
                  (fun k a => clearAt a (k * (start * start))) := by
                rw [harr'_eq]; unfold clearMultiples; simp [hne0]
              obtain ⟨hfsz, hfget⟩ := foldRange_clear_spec 1 (arr.size / (start * start)) arr
                (fun k => k * (start * start))
              have ht' : (foldRange 1 (arr.size / (start * start)) arr
                  (fun k a => clearAt a (k * (start * start))))[0]'(by rw [hfsz, hsize]; omega) = true := by
                simpa only [hdef] using ht
              have h0t := ((hfget 0 (by rw [hsize]; omega)).mp ht').1
              rw [h0_false] at h0t; exact absurd h0t (by decide)
            have hnot_mem : (0 : ℕ) % 60 ∉ wheel60Strands := by
              intro h; have := (mod_sixty_mem_wheel60Strands_iff 0).mp h
              rw [Nat.coprime_zero_left] at this; omega
            simp [hclr0_not_true, hnot_mem]
          · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
            have hget_n := hclr_get n hnpos (by rw [hsize]; omega)
            have hget_n' : arr'[n]'(by rw [hs']; omega) = true ↔
                arr[n]'(by rw [hsize]; omega) = true ∧ ¬(start * start ∣ n) := by
              simpa only [harr'_eq] using hget_n
            rw [hget_n', hinv n hn]
            constructor
            · rintro ⟨⟨hm, ho, hall⟩, hns⟩
              refine ⟨hm, ho, fun p hp hp7 hplt => ?_⟩
              by_cases hpeq : p = start
              · subst hpeq; exact hns
              · exact hall p hp hp7 (by omega)
            · rintro ⟨hm, ho, hall⟩
              exact ⟨⟨hm, ho, fun p hp hp7 hplt => hall p hp hp7 (by omega)⟩,
                hall start hq_prime hstart (by omega)⟩
        · -- `start` is composite (≥ 7), so `arr[start] = false`!
          have hq_false : arr[start]'hq_lt = false := by
            by_contra h
            have ht : arr[start]'hq_lt = true := by revert h; cases arr[start]'hq_lt <;> decide
            obtain ⟨hm, ho, hall⟩ := (hinv start hq_le).mp ht
            have hcop := (mod_sixty_mem_wheel60Strands_iff start).mp hm
            have hsq : Squarefree start := by
              rw [squarefree_iff_no_prime_sq_dvd hcop]
              intro p hp hp7 hdvd
              have hlt : p < start := by
                have hle : p * p ≤ start := Nat.le_of_dvd (by omega) hdvd
                nlinarith only [hle, hp7]
              exact hall p hp hp7 hlt hdvd
            exact hq_prime ((atkin_wheel60_complete_iff (by omega) hcop hsq).mpr ho)
          have harr'_eq : arr' = arr := by
            dsimp only [arr', stepFn]; simp [hq_lt, hq_false]
          refine ⟨by rw [harr'_eq]; exact hsize, fun n hn => ?_⟩
          have hinv' := hinv n hn
          have heq_get : arr'[n]'(by rw [harr'_eq, hsize]; omega) =
              arr[n]'(by rw [hsize]; omega) := by simp only [harr'_eq]
          rw [heq_get, hinv']
          constructor
          · rintro ⟨hm, ho, hall⟩
            refine ⟨hm, ho, fun p hp hp7 hplt => ?_⟩
            have hne : p ≠ start := fun h => hq_prime (h ▸ hp)
            exact hall p hp hp7 (by omega)
          · rintro ⟨hm, ho, hall⟩
            exact ⟨hm, ho, fun p hp hp7 hplt => hall p hp hp7 (by omega)⟩
      · -- `start > L`: `stepFn` is a no-op AND no `p ≥ start > L` has `p * p ∣ n` for `0 < n ≤ L`
        have hq_nlt : ¬(start < arr.size) := by rw [hsize]; omega
        have harr'_eq : arr' = arr := by
          dsimp only [arr', stepFn]; simp [hq_nlt]
        refine ⟨by rw [harr'_eq]; exact hsize, fun n hn => ?_⟩
        have heq_get : arr'[n]'(by rw [harr'_eq, hsize]; omega) =
            arr[n]'(by rw [hsize]; omega) := by simp only [harr'_eq]
        rw [heq_get, hinv n hn]
        constructor
        · rintro ⟨hm, ho, hall⟩
          refine ⟨hm, ho, fun p hp hp7 hplt => ?_⟩
          by_cases hpeq : p = start
          · subst hpeq
            intro hdvd
            have hn0 : n ≠ 0 := by
              intro h0; subst h0
              have := (mod_sixty_mem_wheel60Strands_iff 0).mp hm
              rw [Nat.coprime_zero_left] at this; omega
            have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
            nlinarith only [hle, hq_le, hstart, hn]
          · exact hall p hp hp7 (by omega)
        · rintro ⟨hm, ho, hall⟩
          exact ⟨hm, ho, fun p hp hp7 hplt => hall p hp hp7 (by omega)⟩
    obtain ⟨hs', hinv'⟩ := hstep_spec
    obtain ⟨hs_final, hinv_final⟩ := ih (start + 1) arr' (by omega) hs' hinv'
    have hadd : start + 1 + k = start + (k + 1) := by omega
    refine ⟨hs_final, fun n hn => ?_⟩
    change (foldRange (start + 1) k arr' (fun q a =>
      if h : q < a.size then if a[q] then clearMultiples a (q * q) else a else a))[n]'(by
        rw [hs_final]; omega) = true ↔ _
    simpa only [hadd] using hinv_final n hn

/-- **Exact Specification of `atkinSieveTable L`**:
for every `n ≤ L`, `(atkinSieveTable L)[n] = true ↔ 5 < n ∧ n.Prime`. -/
theorem atkinSieveTable_spec (L : ℕ) :
    ∃ hsize : (atkinSieveTable L).size = L + 1,
    ∀ (n : ℕ) (hn : n ≤ L),
      (atkinSieveTable L)[n]'(by rw [hsize]; omega) = true ↔ 5 < n ∧ n.Prime := by
  obtain ⟨hs3, hg3⟩ := atkin_flip_phases_spec L
  have hinv0 : ∀ (n : ℕ) (hn : n ≤ L),
      (atkinFlipTable L)[n]'(by rw [hs3]; omega) = true ↔
        n % 60 ∈ wheel60Strands ∧ Odd (atkinSolutions n).card ∧
        ∀ p : ℕ, p.Prime → 7 ≤ p → p < 7 → ¬(p * p ∣ n) := by
    intro n hn
    rw [hg3 n hn]
    constructor
    · rintro ⟨hm, ho⟩; exact ⟨hm, ho, fun _ _ h1 h2 => by omega⟩
    · rintro ⟨hm, ho, _⟩; exact ⟨hm, ho⟩
  obtain ⟨hs_fin, hg_fin⟩ :=
    atkin_elim_loop_spec L 7 (Nat.sqrt L + 1 - 7) (atkinFlipTable L) le_rfl hs3 hinv0
  refine ⟨hs_fin, fun n hn => ?_⟩
  change (foldRange 7 (Nat.sqrt L + 1 - 7) (atkinFlipTable L) _)[n]'(by rw [hs_fin]; omega) = true ↔ _
  rw [hg_fin n hn]
  constructor
  · rintro ⟨hm, ho, hall⟩
    have hcop := (mod_sixty_mem_wheel60Strands_iff n).mp hm
    have hgt5 : 5 < n := by
      by_contra hle5
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Nat.coprime_zero_left] at hcop; omega
      · rw [atkinSolutions_one] at ho; simp at ho
      · exact absurd hcop (by decide)
      · exact absurd hcop (by decide)
      · exact absurd hcop (by decide)
      · exact absurd hcop (by decide)
    have hsq : Squarefree n := by
      rw [squarefree_iff_no_prime_sq_dvd hcop]
      intro p hp hp7 hdvd
      have hle_n : p * p ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hle_L : p * p ≤ L := le_trans hle_n hn
      have hle_sqrt : p ≤ Nat.sqrt L := Nat.le_sqrt.mpr hle_L
      exact hall p hp hp7 (by omega) hdvd
    exact ⟨hgt5, (atkin_wheel60_complete_iff (by omega) hcop hsq).mpr ho⟩
  · rintro ⟨hgt5, hp⟩
    obtain ⟨_, hcop, hsq, ho⟩ :=
      ((atkin_prime_iff n).mp hp).resolve_left (by omega) |>.resolve_left (by omega)
        |>.resolve_left (by omega)
    refine ⟨(mod_sixty_mem_wheel60Strands_iff n).mpr hcop, ho, fun p hp' _ _ hdvd => ?_⟩
    exact hp'.not_isUnit (hsq p hdvd)

/-! ## Section 5: List Correctness, Sortedness, Nodup, and Prime Counting Equality -/

private lemma collectTrueFrom7_go_spec (arr : Array Bool) (i : ℕ) (acc : List ℕ)
    (hacc_gt : ∀ x ∈ acc, i < x) (hacc_sorted : acc.Pairwise (· < ·)) :
    (∀ n, n ∈ collectTrueFrom7.go arr i acc ↔
      (7 ≤ n ∧ n ≤ i ∧ ∃ h : n < arr.size, arr[n] = true) ∨ n ∈ acc) ∧
    (collectTrueFrom7.go arr i acc).Pairwise (· < ·) := by
  induction i generalizing acc with
  | zero =>
    unfold collectTrueFrom7.go
    simp only [Nat.reduceLT, ↓reduceIte]
    refine ⟨fun n => ?_, hacc_sorted⟩
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨h1, h2, _⟩ | h)
      · omega
      · exact h
  | succ k ih =>
    unfold collectTrueFrom7.go
    by_cases hlt7 : k + 1 < 7
    · simp only [hlt7, ↓reduceIte]
      refine ⟨fun n => ?_, hacc_sorted⟩
      constructor
      · intro h; exact Or.inr h
      · rintro (⟨h1, h2, _⟩ | h)
        · omega
        · exact h
    · simp only [hlt7, ↓reduceIte, Nat.add_sub_cancel]
      set acc' := if h : k + 1 < arr.size then if arr[k + 1] then (k + 1) :: acc else acc else acc
      have hacc'_gt : ∀ x ∈ acc', k < x := by
        intro x hx
        dsimp only [acc'] at hx
        split_ifs at hx
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hacc_gt x hx'; omega
        · have := hacc_gt x hx; omega
        · have := hacc_gt x hx; omega
      have hacc'_sorted : acc'.Pairwise (· < ·) := by
        dsimp only [acc']
        split_ifs
        · exact List.pairwise_cons.mpr ⟨fun x hx => hacc_gt x hx, hacc_sorted⟩
        · exact hacc_sorted
        · exact hacc_sorted
      obtain ⟨hmem_ih, hsort_ih⟩ := ih acc' hacc'_gt hacc'_sorted
      refine ⟨fun n => ?_, hsort_ih⟩
      rw [hmem_ih]
      dsimp only [acc']
      by_cases hsz : k + 1 < arr.size
      · by_cases hval : arr[k + 1] = true
        · simp only [hsz, hval, ↓reduceDIte, ↓reduceIte, List.mem_cons]
          constructor
          · rintro (⟨h7, hle, hs, hv⟩ | rfl | hacc)
            · exact Or.inl ⟨h7, by omega, hs, hv⟩
            · exact Or.inl ⟨by omega, le_rfl, hsz, hval⟩
            · exact Or.inr hacc
          · rintro (⟨h7, hle, hs, hv⟩ | hacc)
            · by_cases heq : n = k + 1
              · exact Or.inr (Or.inl heq)
              · exact Or.inl ⟨h7, by omega, hs, hv⟩
            · exact Or.inr (Or.inr hacc)
        · simp only [hsz, hval, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (⟨h7, hle, hs, hv⟩ | hacc)
            · exact Or.inl ⟨h7, by omega, hs, hv⟩
            · exact Or.inr hacc
          · rintro (⟨h7, hle, hs, hv⟩ | hacc)
            · by_cases heq : n = k + 1
              · subst heq; exact absurd hv hval
              · exact Or.inl ⟨h7, by omega, hs, hv⟩
            · exact Or.inr hacc
      · simp only [hsz, ↓reduceDIte]
        constructor
        · rintro (⟨h7, hle, hs, hv⟩ | hacc)
          · exact Or.inl ⟨h7, by omega, hs, hv⟩
          · exact Or.inr hacc
        · rintro (⟨h7, hle, hs, hv⟩ | hacc)
          · by_cases heq : n = k + 1
            · subst heq; exact absurd hs hsz
            · exact Or.inl ⟨h7, by omega, hs, hv⟩
          · exact Or.inr hacc

/-- **Exact Membership Theorem for the Executable Sieve of Atkin**:
a natural number `n` is output by `sieveOfAtkin L` **if and only if** `n ≤ L` and `n` is prime. -/
theorem sieveOfAtkin_mem_iff_prime (L n : ℕ) :
    n ∈ sieveOfAtkin L ↔ n ≤ L ∧ n.Prime := by
  obtain ⟨hsize, hspec⟩ := atkinSieveTable_spec L
  obtain ⟨hmem_c, _⟩ := collectTrueFrom7_go_spec (atkinSieveTable L) L []
    (fun _ h => absurd h (List.not_mem_nil)) List.Pairwise.nil
  unfold sieveOfAtkin collectTrueFrom7
  rw [List.mem_append, List.mem_filter, hmem_c]
  simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro (⟨rfl | rfl | rfl, hle⟩ | ⟨h7, hle, hs, hv⟩)
    · exact ⟨hle, by norm_num⟩
    · exact ⟨hle, by norm_num⟩
    · exact ⟨hle, by norm_num⟩
    · exact ⟨hle, ((hspec n hle).mp hv).2⟩
  · rintro ⟨hle, hp⟩
    by_cases h7 : 7 ≤ n
    · right
      have hlt : n < (atkinSieveTable L).size := by rw [hsize]; omega
      exact ⟨h7, hle, hlt, (hspec n hle).mpr ⟨by omega, hp⟩⟩
    · left
      have := hp.two_le
      have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Or.inl rfl, hle⟩
      · exact ⟨Or.inr (Or.inl rfl), hle⟩
      · exact absurd hp (by norm_num)
      · exact ⟨Or.inr (Or.inr rfl), hle⟩
      · exact absurd hp (by norm_num)

/-- The output of `sieveOfAtkin L` is strictly ascending. -/
theorem sieveOfAtkin_sorted (L : ℕ) : (sieveOfAtkin L).Pairwise (· < ·) := by
  obtain ⟨hmem_c, hsort_c⟩ := collectTrueFrom7_go_spec (atkinSieveTable L) L []
    (fun _ h => absurd h (List.not_mem_nil)) List.Pairwise.nil
  unfold sieveOfAtkin collectTrueFrom7
  rw [List.pairwise_append]
  refine ⟨?_, hsort_c, ?_⟩
  · refine List.Pairwise.filter _ ?_
    decide
  · intro a ha b hb
    rw [List.mem_filter] at ha
    have ha5 : a ≤ 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha.1 with rfl | rfl | rfl <;> omega
    have hb7 : 7 ≤ b := by
      rcases (hmem_c b).mp hb with ⟨h7, _, _, _⟩ | hnil
      · exact h7
      · exact absurd hnil (List.not_mem_nil)
    omega

/-- The output of `sieveOfAtkin L` has no duplicate entries. -/
theorem sieveOfAtkin_nodup (L : ℕ) : (sieveOfAtkin L).Nodup :=
  (sieveOfAtkin_sorted L).imp (fun h => ne_of_lt h)

/-- The number of primes produced by `sieveOfAtkin L` equals `Nat.primeCounting L` (`π(L)`). -/
theorem sieveOfAtkin_length (L : ℕ) : (sieveOfAtkin L).length = Nat.primeCounting L := by
  have hfinset : (sieveOfAtkin L).toFinset = (Finset.range (L + 1)).filter Nat.Prime := by
    ext n
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, sieveOfAtkin_mem_iff_prime,
      Nat.lt_succ_iff]
  rw [← List.toFinset_card_of_nodup (sieveOfAtkin_nodup L), hfinset]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

end Primorial
