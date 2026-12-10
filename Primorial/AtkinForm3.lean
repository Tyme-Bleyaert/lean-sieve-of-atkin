/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sieve of Atkin — Theorem 6.3 (`3x² - y² = n`, `x > y > 0`)

This module proves the third and final quadratic-form parity theorem of the
**Sieve of Atkin** (Atkin & Bernstein, *Prime sieves using binary quadratic forms*,
Math. Comp. 73 (2004), Theorem 6.3):

> For any squarefree integer `n ≥ 2` with `n % 12 = 11` (covering the four Wheel-60
> strands `r ∈ {11, 23, 47, 59}`), `n` is prime **if and only if** the number of
> integer pairs `(x, y)` with `x > y > 0` satisfying `3 * x^2 - y^2 = n` is **odd**.

## Proof Architecture (pure integer arithmetic in `ℤ[√3]`)

To keep compilation fast and completely free of real-number / logarithm dependencies,
we build a self-contained ring `ZSqrt3` (`y + x√3`, norm `y² - 3x²`) and prove:
1. `ZSqrt3` is a `EuclideanDomain` (via nearest-integer rounding `intRoundDiv`,
   giving `4 * |N(r · b̄)| ≤ 3 * N(b)² < 4 * N(b)²`), hence a UFD where every element
   of prime absolute norm is prime.
2. Every unit in `ZSqrt3` has norm `+1` (since `y² - 3x² ≡ -1 (mod 3)` is impossible).
3. **Pure-integer fundamental domains** for the infinite unit group `⟨±(2 + √3)⟩`:
   - Negative-norm domain `InDomNeg z`: `0 < z.x ∧ -z.x < z.y ∧ z.y < z.x`
     (exact bijection `domNeg n ↔ Bool × atkinSolutions3m n` when `3 ∤ n`).
   - Positive-norm domain `InDomPos w`: `0 < w.y ∧ -w.y < 3 * w.x ∧ 3 * w.x < w.y`.
   Both existence (strong induction using `ε = 2 + √3`, `ε⁻¹ = 2 - √3`) and uniqueness
   (4-quadrant sign check using `|u.x| < |u.y| ≤ 2|u.x|`) use pure integer arithmetic.
4. Quadratic reciprocity for `3` modulo primes `p ≥ 5`:
   `IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11`.
5. **Prime case (`atkin_3x2_sub_y2_prime`)**: for `p.Prime`, `p % 12 = 11`, `p` splits
   with norm `-p`, giving `|domNeg p| = 2` and `(atkinSolutions3m p).card = 1`.
6. **Composite case (`atkin_3x2_sub_y2_composite`)**: for squarefree composite `n`
   with `n % 12 = 11` and `p = n.minFac`, `m = n / p`:
   - If `p % 12 ∈ {5, 7}`: `3` is a nonsquare mod `p`, so `atkinSolutions3m n = ∅` (card `0`).
   - If `p % 12 = 1`: `p` splits with norm `+p`; bijection `Bool × domNeg m ≃ domNeg n`
     gives `(atkinSolutions3m n).card = (domNeg m).card`, which is even (`y ↦ -y`).
   - If `p % 12 = 11`: `p` splits with norm `-p` and `m % 12 = 1`; bijection
     `Bool × domPos m ≃ domNeg n` gives `(atkinSolutions3m n).card = (domPos m).card`,
     which is even (`x ↦ -x`, using `Squarefree m` and `2 ≤ m`).
-/

namespace Primorial

/-! ## Section 1: The ring `ℤ[√3]` and its Euclidean structure -/

/-- Elements of `ℤ[√3]` written as `y + x√3` (with `norm = y² - 3x²`). -/
@[ext]
structure ZSqrt3 where
  y : ℤ
  x : ℤ
  deriving DecidableEq, Repr

namespace ZSqrt3

def zero : ZSqrt3 := ⟨0, 0⟩
def one : ZSqrt3 := ⟨1, 0⟩
def add (a b : ZSqrt3) : ZSqrt3 := ⟨a.y + b.y, a.x + b.x⟩
def neg (a : ZSqrt3) : ZSqrt3 := ⟨-a.y, -a.x⟩
def mul (a b : ZSqrt3) : ZSqrt3 := ⟨a.y * b.y + 3 * a.x * b.x, a.y * b.x + a.x * b.y⟩
def conj (a : ZSqrt3) : ZSqrt3 := ⟨a.y, -a.x⟩
def norm (a : ZSqrt3) : ℤ := a.y * a.y - 3 * a.x * a.x

instance : Zero ZSqrt3 := ⟨zero⟩
instance : One ZSqrt3 := ⟨one⟩
instance : Add ZSqrt3 := ⟨add⟩
instance : Neg ZSqrt3 := ⟨neg⟩
instance : Mul ZSqrt3 := ⟨mul⟩

@[simp] lemma zero_y : (0 : ZSqrt3).y = 0 := rfl
@[simp] lemma zero_x : (0 : ZSqrt3).x = 0 := rfl
@[simp] lemma one_y : (1 : ZSqrt3).y = 1 := rfl
@[simp] lemma one_x : (1 : ZSqrt3).x = 0 := rfl
@[simp] lemma add_y (a b : ZSqrt3) : (a + b).y = a.y + b.y := rfl
@[simp] lemma add_x (a b : ZSqrt3) : (a + b).x = a.x + b.x := rfl
@[simp] lemma neg_y (a : ZSqrt3) : (-a).y = -a.y := rfl
@[simp] lemma neg_x (a : ZSqrt3) : (-a).x = -a.x := rfl
@[simp] lemma mul_y (a b : ZSqrt3) : (a * b).y = a.y * b.y + 3 * a.x * b.x := rfl
@[simp] lemma mul_x (a b : ZSqrt3) : (a * b).x = a.y * b.x + a.x * b.y := rfl
@[simp] lemma conj_y (a : ZSqrt3) : a.conj.y = a.y := rfl
@[simp] lemma conj_x (a : ZSqrt3) : a.conj.x = -a.x := rfl

instance : CommRing ZSqrt3 where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma sub_y (a b : ZSqrt3) : (a - b).y = a.y - b.y := by
  change (a + -b).y = a.y - b.y; simp [sub_eq_add_neg]
@[simp] lemma sub_x (a b : ZSqrt3) : (a - b).x = a.x - b.x := by
  change (a + -b).x = a.x - b.x; simp [sub_eq_add_neg]

@[simp] lemma natCast_y (n : ℕ) : (n : ZSqrt3).y = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, add_y, ih, one_y, Nat.cast_succ]

@[simp] lemma natCast_x (n : ℕ) : (n : ZSqrt3).x = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, add_x, ih, one_x, add_zero]

@[simp] lemma intCast_y (n : ℤ) : (n : ZSqrt3).y = n := by
  cases n with
  | ofNat k => exact natCast_y k
  | negSucc k =>
    rw [Int.cast_negSucc, neg_y, natCast_y]
    rfl

@[simp] lemma intCast_x (n : ℤ) : (n : ZSqrt3).x = 0 := by
  cases n with
  | ofNat k => exact natCast_x k
  | negSucc k =>
    rw [Int.cast_negSucc, neg_x, natCast_x]
    rfl

@[simp] lemma conj_zero : conj 0 = 0 := rfl
@[simp] lemma conj_one : conj 1 = 1 := rfl
@[simp] lemma conj_conj (a : ZSqrt3) : a.conj.conj = a := by ext <;> simp
@[simp] lemma conj_neg (a : ZSqrt3) : (-a).conj = -a.conj := by ext <;> simp
@[simp] lemma conj_add (a b : ZSqrt3) : (a + b).conj = a.conj + b.conj := by
  ext
  · simp
  · simp; ring
@[simp] lemma conj_mul (a b : ZSqrt3) : (a * b).conj = a.conj * b.conj := by
  ext
  · simp
  · simp; ring

@[simp] lemma norm_zero : norm 0 = 0 := rfl
@[simp] lemma norm_one : norm 1 = 1 := rfl
@[simp] lemma norm_neg (a : ZSqrt3) : (-a).norm = a.norm := by unfold norm; simp
@[simp] lemma norm_conj (a : ZSqrt3) : a.conj.norm = a.norm := by unfold norm; simp

lemma norm_mul (a b : ZSqrt3) : (a * b).norm = a.norm * b.norm := by
  unfold norm; simp only [mul_y, mul_x]; ring

lemma mul_conj (a : ZSqrt3) : a * a.conj = (a.norm : ZSqrt3) := by
  ext
  · simp only [mul_y, conj_y, conj_x, intCast_y, norm]; ring
  · simp only [mul_x, conj_y, conj_x, intCast_x]; ring

lemma norm_natCast (n : ℕ) : (n : ZSqrt3).norm = (n : ℤ) * (n : ℤ) := by
  unfold norm; simp

lemma norm_intCast (n : ℤ) : (n : ZSqrt3).norm = n * n := by
  unfold norm; simp

/-- Pure-integer proof that `y² = 3x²` has only the trivial integer solution `y = x = 0`. -/
lemma norm_eq_zero_iff (a : ZSqrt3) : a.norm = 0 ↔ a = 0 := by
  constructor
  · intro h
    suffices ∀ k : ℕ, ∀ y x : ℤ, x.natAbs = k → y * y - 3 * x * x = 0 → y = 0 ∧ x = 0 by
      have ⟨hy, hx⟩ := this a.x.natAbs a.y a.x rfl h
      exact ZSqrt3.ext hy hx
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y x hxk hsq
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y = 0 := by nlinarith only [hsq]
        exact ⟨hy0, rfl⟩
      · have hy3 : y % 3 = 0 := by
          have h3 : y * y = 3 * (x * x) := by linarith
          have hmod : (y * y) % 3 = 0 := by omega
          rw [Int.mul_emod] at hmod
          have h012 : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
          rcases h012 with h0 | h1 | h2
          · exact h0
          · rw [h1] at hmod; omega
          · rw [h2] at hmod; omega
        set y' := y / 3
        have hy_eq : y = 3 * y' := by omega
        have hxsq : x * x = 3 * (y' * y') := by rw [hy_eq] at hsq; linarith
        have hx3 : x % 3 = 0 := by
          have hmod : (x * x) % 3 = 0 := by omega
          rw [Int.mul_emod] at hmod
          have h012 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
          rcases h012 with h0 | h1 | h2
          · exact h0
          · rw [h1] at hmod; omega
          · rw [h2] at hmod; omega
        set x' := x / 3
        have hx_eq : x = 3 * x' := by omega
        have hsq' : y' * y' - 3 * x' * x' = 0 := by rw [hx_eq] at hxsq; linarith
        have hlt : x'.natAbs < k := by
          have hkpos : 0 < k := by rw [← hxk]; exact Int.natAbs_pos.mpr hx0
          have h3 : x.natAbs = 3 * x'.natAbs := by
            rw [hx_eq, Int.natAbs_mul]; rfl
          omega
        have ⟨hy'0, hx'0⟩ := ih x'.natAbs hlt y' x' rfl hsq'
        exact ⟨by omega, by omega⟩
  · rintro rfl; rfl

instance : Nontrivial ZSqrt3 := ⟨⟨0, 1, by intro h; exact absurd (congrArg ZSqrt3.y h) (by decide)⟩⟩

instance : NoZeroDivisors ZSqrt3 where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have h0 : a.norm * b.norm = 0 := by rw [← norm_mul, hab, norm_zero]
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)

instance : IsDomain ZSqrt3 := NoZeroDivisors.to_isDomain _

/-- Modulo 3, `y² - 3x²` is never `2`, so `z.norm` can never equal `-1`. -/
lemma norm_ne_neg_one (a : ZSqrt3) : a.norm ≠ -1 := by
  intro h
  unfold norm at h
  have h3 : a.y * a.y = 3 * (a.x * a.x) - 1 := by linarith
  have hmod : (a.y * a.y) % 3 = 2 := by omega
  rw [Int.mul_emod] at hmod
  have h012 : a.y % 3 = 0 ∨ a.y % 3 = 1 ∨ a.y % 3 = 2 := by omega
  rcases h012 with h0 | h1 | h2
  · rw [h0] at hmod; omega
  · rw [h1] at hmod; omega
  · rw [h2] at hmod; omega

/-- Modulo 4, `y² - 3x² ≡ y² + x² (mod 4)` is never `3`. -/
lemma norm_mod_four_ne_three (a : ZSqrt3) : a.norm % 4 ≠ 3 := by
  unfold norm
  have hy : (a.y * a.y) % 4 = 0 ∨ (a.y * a.y) % 4 = 1 := by
    rw [Int.mul_emod]
    have h4 : a.y % 4 = 0 ∨ a.y % 4 = 1 ∨ a.y % 4 = 2 ∨ a.y % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;> decide
  have hx : (a.x * a.x) % 4 = 0 ∨ (a.x * a.x) % 4 = 1 := by
    rw [Int.mul_emod]
    have h4 : a.x % 4 = 0 ∨ a.x % 4 = 1 ∨ a.x % 4 = 2 ∨ a.x % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> rw [h] <;> decide
  have h3x : (3 * a.x * a.x) % 4 = (3 * ((a.x * a.x) % 4)) % 4 := by
    have : 3 * a.x * a.x = 3 * (a.x * a.x) := by ring
    rw [this, Int.mul_emod]; simp
  rcases hy with hy | hy <;> rcases hx with hx | hx <;> omega

/-- Every unit in `ℤ[√3]` has norm `+1` (and conversely). -/
lemma isUnit_iff_norm_eq_one (a : ZSqrt3) : IsUnit a ↔ a.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : (u : ZSqrt3).norm * (↑u⁻¹ : ZSqrt3).norm = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    have hpm : (u : ZSqrt3).norm = 1 ∨ (u : ZSqrt3).norm = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    rcases hpm with h | h
    · exact h
    · exact absurd h (norm_ne_neg_one _)
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨a.conj, ?_⟩
    rw [mul_conj, h]; rfl

lemma norm_natAbs_eq_one_iff (a : ZSqrt3) : a.norm.natAbs = 1 ↔ a.norm = 1 := by
  constructor
  · intro h
    rcases Int.natAbs_eq_iff.mp h with h1 | h2
    · exact h1
    · exact absurd h2 (norm_ne_neg_one a)
  · intro h; rw [h]; rfl

/-- Pure-integer nearest-integer division `⌊(2x + d) / (2d)⌋` for `d > 0`. -/
def intRoundDiv (x d : ℤ) : ℤ := (2 * x + d) / (2 * d)

private lemma intRoundDiv_spec (x d : ℤ) (hd : 0 < d) :
    -d ≤ 2 * (x - intRoundDiv x d * d) ∧ 2 * (x - intRoundDiv x d * d) ≤ d := by
  unfold intRoundDiv
  have h2d : 0 < 2 * d := by omega
  have hrem_nonneg := Int.emod_nonneg (2 * x + d) (ne_of_gt h2d)
  have hrem_lt := Int.emod_lt_of_pos (2 * x + d) h2d
  have hdiv := Int.mul_ediv_add_emod (2 * x + d) (2 * d)
  constructor <;> linarith

/-- Euclidean quotient in `ℤ[√3]` via rounding `a * b.conj / b.norm`. -/
def div (a b : ZSqrt3) : ZSqrt3 :=
  let d := b.norm
  let p := a * b.conj
  if 0 < d then ⟨intRoundDiv p.y d, intRoundDiv p.x d⟩
  else if d < 0 then ⟨intRoundDiv (-p.y) (-d), intRoundDiv (-p.x) (-d)⟩
  else 0

def mod (a b : ZSqrt3) : ZSqrt3 := a - b * div a b

/-- Euclidean norm decrease: `|(a % b).norm| < |b.norm|` for all `b ≠ 0`. -/
lemma norm_mod_lt (a : ZSqrt3) {b : ZSqrt3} (hb : b ≠ 0) :
    (mod a b).norm.natAbs < b.norm.natAbs := by
  set d := b.norm
  have hd_ne : d ≠ 0 := fun h => hb ((norm_eq_zero_iff b).mp h)
  set p := a * b.conj
  set q := div a b
  set r := mod a b
  have hrb : r * b.conj = ⟨p.y - q.y * d, p.x - q.x * d⟩ := by
    have h1 : r * b.conj = a * b.conj - q * (b * b.conj) := by
      show (a - b * q) * b.conj = a * b.conj - q * (b * b.conj); ring
    rw [h1, mul_conj]
    ext <;> simp [p, d]
  set ry := p.y - q.y * d
  set rx := p.x - q.x * d
  have hry4 : 4 * (ry * ry) ≤ d * d := by
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have hq : q = ⟨intRoundDiv (-p.y) (-d), intRoundDiv (-p.x) (-d)⟩ := by
        show div a b = _; unfold div; simp [d, p, hd_neg, not_lt.mpr (le_of_lt hd_neg)]
      have hspec := intRoundDiv_spec (-p.y) (-d) (by omega)
      have hqy : q.y = intRoundDiv (-p.y) (-d) := by rw [hq]
      have hbd : d ≤ 2 * ry ∧ 2 * ry ≤ -d := by
        have : -(-d) ≤ 2 * (-p.y - q.y * (-d)) ∧ 2 * (-p.y - q.y * (-d)) ≤ -d := by
          rw [hqy]; exact hspec
        constructor <;> linarith
      nlinarith only [hbd.1, hbd.2]
    · have hq : q = ⟨intRoundDiv p.y d, intRoundDiv p.x d⟩ := by
        show div a b = _; unfold div; simp [d, p, hd_pos]
      have hspec := intRoundDiv_spec p.y d hd_pos
      have hqy : q.y = intRoundDiv p.y d := by rw [hq]
      have hbd : -d ≤ 2 * ry ∧ 2 * ry ≤ d := by dsimp only [ry]; rw [hqy]; exact hspec
      nlinarith only [hbd.1, hbd.2]
  have hrx4 : 4 * (rx * rx) ≤ d * d := by
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have hq : q = ⟨intRoundDiv (-p.y) (-d), intRoundDiv (-p.x) (-d)⟩ := by
        show div a b = _; unfold div; simp [d, p, hd_neg, not_lt.mpr (le_of_lt hd_neg)]
      have hspec := intRoundDiv_spec (-p.x) (-d) (by omega)
      have hqx : q.x = intRoundDiv (-p.x) (-d) := by rw [hq]
      have hbd : d ≤ 2 * rx ∧ 2 * rx ≤ -d := by
        have : -(-d) ≤ 2 * (-p.x - q.x * (-d)) ∧ 2 * (-p.x - q.x * (-d)) ≤ -d := by
          rw [hqx]; exact hspec
        constructor <;> linarith
      nlinarith only [hbd.1, hbd.2]
    · have hq : q = ⟨intRoundDiv p.y d, intRoundDiv p.x d⟩ := by
        show div a b = _; unfold div; simp [d, p, hd_pos]
      have hspec := intRoundDiv_spec p.x d hd_pos
      have hqx : q.x = intRoundDiv p.x d := by rw [hq]
      have hbd : -d ≤ 2 * rx ∧ 2 * rx ≤ d := by dsimp only [rx]; rw [hqx]; exact hspec
      nlinarith only [hbd.1, hbd.2]
  have hnorm_rb : (r * b.conj).norm = r.norm * d := by rw [norm_mul, norm_conj]
  have hnorm_eq : (r * b.conj).norm = ry * ry - 3 * rx * rx := by
    rw [hrb]; rfl
  have hd2_pos : 0 < d * d := mul_self_pos.mpr hd_ne
  have hupper : 4 * (r.norm * d) < 4 * (d * d) := by
    rw [← hnorm_rb, hnorm_eq]
    have hrx_nn : 0 ≤ rx * rx := mul_self_nonneg rx
    nlinarith only [hry4, hrx_nn, hd2_pos]
  have hlower : -(4 * (d * d)) < 4 * (r.norm * d) := by
    rw [← hnorm_rb, hnorm_eq]
    have hry_nn : 0 ≤ ry * ry := mul_self_nonneg ry
    nlinarith only [hrx4, hry_nn, hd2_pos]
  have habs_lt : (r.norm * d).natAbs < (d * d).natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul] at habs_lt
  exact Nat.lt_of_mul_lt_mul_right habs_lt

noncomputable instance : EuclideanDomain ZSqrt3 where
  quotient := div
  quotient_zero a := by unfold div; simp
  remainder := mod
  quotient_mul_add_remainder_eq a b := by
    show b * div a b + (a - b * div a b) = a; ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : ZSqrt3 => a.norm.natAbs) wellFounded_lt
  remainder_lt a b hb := norm_mod_lt a hb
  mul_left_not_lt a b hb := by
    show ¬((a * b).norm.natAbs < a.norm.natAbs)
    rw [norm_mul, Int.natAbs_mul]
    have hb_pos : 0 < b.norm.natAbs :=
      Int.natAbs_pos.mpr (fun h => hb ((norm_eq_zero_iff b).mp h))
    exact Nat.not_lt.mpr (Nat.le_mul_of_pos_right _ hb_pos)

/-- Any element of `ℤ[√3]` whose absolute norm is a rational prime is prime in `ℤ[√3]`. -/
lemma prime_of_norm_abs_prime {π : ZSqrt3} {p : ℕ} (hp : p.Prime)
    (hnorm : π.norm.natAbs = p) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (isUnit_iff_norm_eq_one π).mp hu
    rw [h1] at hnorm
    exact hp.ne_one hnorm.symm
  · intro u v huv
    have hmul : u.norm.natAbs * v.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← norm_mul, ← huv, hnorm]
    rcases (Nat.dvd_prime hp).mp ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
    · exact Or.inl ((isUnit_iff_norm_eq_one u).mpr ((norm_natAbs_eq_one_iff u).mp hu1))
    · have hv1 : v.norm.natAbs = 1 := by
        rw [hup] at hmul
        exact Nat.mul_left_cancel hp.pos (by rw [hmul, mul_one])
      exact Or.inr ((isUnit_iff_norm_eq_one v).mpr ((norm_natAbs_eq_one_iff v).mp hv1))

/-- For any prime `p ≥ 5` and `π ∈ ℤ[√3]` of absolute norm `p`, `π` does not divide `π.conj`. -/
lemma not_dvd_conj_of_norm_abs_prime {π : ZSqrt3} {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnorm : π.norm.natAbs = p) : ¬(π ∣ π.conj) := by
  intro hdvd
  have h1 : π ∣ π + π.conj := dvd_add dvd_rfl hdvd
  have h2 : π ∣ π - π.conj := dvd_sub dvd_rfl hdvd
  have hsum : π + π.conj = ⟨2 * π.y, 0⟩ := by
    ext
    · simp; ring
    · simp
  have hdiff : π - π.conj = ⟨0, 2 * π.x⟩ := by
    ext
    · simp
    · simp; ring
  rw [hsum] at h1
  rw [hdiff] at h2
  rcases h1 with ⟨c₁, hc₁⟩
  rcases h2 with ⟨c₂, hc₂⟩
  have hny : p ∣ 4 * π.y.natAbs ^ 2 := by
    have h := congrArg (fun z : ZSqrt3 => z.norm.natAbs) hc₁
    rw [norm_mul, Int.natAbs_mul, hnorm] at h
    have hLHS : (⟨2 * π.y, 0⟩ : ZSqrt3).norm.natAbs = 4 * π.y.natAbs ^ 2 := by
      show (2 * π.y * (2 * π.y) - 3 * 0 * 0).natAbs = 4 * π.y.natAbs ^ 2
      have : 2 * π.y * (2 * π.y) - 3 * 0 * 0 = (4 : ℤ) * (π.y * π.y) := by ring
      rw [this, Int.natAbs_mul, Int.natAbs_mul]; ring
    rw [hLHS] at h
    exact ⟨c₁.norm.natAbs, h⟩
  have hnx : p ∣ 12 * π.x.natAbs ^ 2 := by
    have h := congrArg (fun z : ZSqrt3 => z.norm.natAbs) hc₂
    rw [norm_mul, Int.natAbs_mul, hnorm] at h
    have hLHS : (⟨0, 2 * π.x⟩ : ZSqrt3).norm.natAbs = 12 * π.x.natAbs ^ 2 := by
      show (0 * 0 - 3 * (2 * π.x) * (2 * π.x)).natAbs = 12 * π.x.natAbs ^ 2
      have : 0 * 0 - 3 * (2 * π.x) * (2 * π.x) = (-12 : ℤ) * (π.x * π.x) := by ring
      rw [this, Int.natAbs_mul, Int.natAbs_mul]; ring
    rw [hLHS] at h
    exact ⟨c₂.norm.natAbs, h⟩
  have hpy : p ∣ π.y.natAbs := by
    have h4 : ¬(p ∣ 4) := by intro h; have := Nat.le_of_dvd (by decide) h; omega
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hny).resolve_left h4)
  have hpx : p ∣ π.x.natAbs := by
    have h12 : ¬(p ∣ 12) := by
      intro h
      have hle := Nat.le_of_dvd (by decide) h
      have hcases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases h with ⟨k, hk⟩; omega
      · exact absurd hp (by norm_num)
      · rcases h with ⟨k, hk⟩; omega
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · rcases h with ⟨k, hk⟩; omega
      · exact absurd hp (by norm_num)
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hnx).resolve_left h12)
  have hpyz : (p : ℤ) ∣ π.y := Int.natCast_dvd.mpr hpy
  have hpxz : (p : ℤ) ∣ π.x := Int.natCast_dvd.mpr hpx
  rcases hpyz with ⟨ky, hky⟩
  rcases hpxz with ⟨kx, hkx⟩
  have hp2 : (p * p : ℤ) ∣ π.norm := by
    refine ⟨ky * ky - 3 * kx * kx, ?_⟩
    unfold norm; rw [hky, hkx]; ring
  have hp2_nat : p * p ∣ π.norm.natAbs := by
    have h' : ((p * p : ℕ) : ℤ) ∣ π.norm := by push_cast; exact hp2
    exact Int.natCast_dvd.mp h'
  rw [hnorm] at hp2_nat
  have hle := Nat.le_of_dvd hp.pos hp2_nat
  nlinarith only [hle, hp5]

/-! ## Section 2: Quadratic reciprocity for `3` modulo primes `p ≥ 5` -/

private lemma zmod3_isSquare_one : IsSquare (1 : ZMod 3) := ⟨1, by decide⟩

private lemma zmod3_not_isSquare_two : ¬IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> revert hr <;> decide

/-- For any prime `p ≥ 5`, `3` is a quadratic residue mod `p` iff `p % 12 = 1` or `p % 12 = 11`. -/
lemma isSquare_three_iff_mod_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hp2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3
    · omega
    · omega
  have hmod3_cast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    have hdiv := Nat.div_add_mod p 3
    have hcast : ((3 * (p / 3) + p % 3 : ℕ) : ZMod 3) = (p : ZMod 3) := congrArg Nat.cast hdiv
    have h30 : (3 : ZMod 3) = 0 := rfl
    rw [← hcast]
    push_cast
    rw [h30, zero_mul, zero_add]
  have hsq_mod3 : IsSquare (p : ZMod 3) ↔ p % 3 = 1 := by
    rw [hmod3_cast]
    have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1]; simp only [Nat.cast_one]
      exact ⟨fun _ => trivial, fun _ => zmod3_isSquare_one⟩
    · rw [h2]; simp only [Nat.cast_ofNat]
      exact ⟨fun h => absurd h zmod3_not_isSquare_two, fun h => by omega⟩
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  change IsSquare ((3 : ℕ) : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11
  rcases hp4 with h4 | h4
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : (3 : ℕ) ≠ 2), hsq_mod3]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4 (by decide : (3 : ℕ) % 4 = 3)
        (by omega : p ≠ 3), hsq_mod3]
    omega

/-- Any prime `p` with `p % 12 = 1` or `p % 12 = 11` splits in `ℤ[√3]`:
there exists `π ∈ ℤ[√3]` with `|π.norm| = p`. -/
lemma exists_norm_abs_eq_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 12 = 1 ∨ p % 12 = 11) :
    ∃ π : ZSqrt3, π.norm.natAbs = p := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have hne2 : p ≠ 2 := by omega
    have hne3 : p ≠ 3 := by omega
    have hne4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by norm_num)
    omega
  have hsq : IsSquare (3 : ZMod p) := (isSquare_three_iff_mod_twelve hp hp5).mpr hmod
  rcases hsq with ⟨r, hr⟩
  set t : ℤ := (r.val : ℤ)
  have hp_dvd_z : (p : ℤ) ∣ t * t - 3 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have h0 : ((t * t - 3 : ℤ) : ZMod p) = 0 := by
      push_cast
      have hrv : ((r.val : ℤ) : ZMod p) = r := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hrv, ← hr, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  have hp_dvd_prod : (p : ZSqrt3) ∣ (⟨t, 1⟩ : ZSqrt3) * ⟨t, -1⟩ := by
    have hprod : (⟨t, 1⟩ : ZSqrt3) * ⟨t, -1⟩ = ((t * t - 3 : ℤ) : ZSqrt3) := by
      ext <;> (simp only [mul_y, mul_x, intCast_y, intCast_x]; ring)
    rw [hprod]
    rcases hp_dvd_z with ⟨k, hk⟩
    refine ⟨(k : ZSqrt3), ?_⟩
    ext <;> simp [hk]
  have hp_not_prime : ¬Prime (p : ZSqrt3) := by
    intro hpr
    rcases hpr.dvd_or_dvd hp_dvd_prod with hd | hd
    · rcases hd with ⟨c, hc⟩
      have hx := congrArg ZSqrt3.x hc
      simp only [mul_x, natCast_y, natCast_x, zero_mul, add_zero] at hx
      have h1 : (p : ℤ) ∣ 1 := ⟨c.x, hx⟩
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      exact hp.ne_one (Nat.dvd_one.mp this)
    · rcases hd with ⟨c, hc⟩
      have hx := congrArg ZSqrt3.x hc
      simp only [mul_x, natCast_y, natCast_x, zero_mul, add_zero] at hx
      have h1 : (p : ℤ) ∣ 1 := ⟨-c.x, by linarith⟩
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
      exact hp.ne_one (Nat.dvd_one.mp this)
  have hp_not_irred : ¬Irreducible (p : ZSqrt3) := by
    rwa [irreducible_iff_prime]
  have hp_not_unit : ¬IsUnit (p : ZSqrt3) := by
    intro hu
    have h1 := (isUnit_iff_norm_eq_one (p : ZSqrt3)).mp hu
    rw [norm_natCast] at h1
    nlinarith only [h1, hp5]
  rw [irreducible_iff] at hp_not_irred
  push Not at hp_not_irred
  rcases hp_not_irred hp_not_unit with ⟨a, b, hab, ha_nu, hb_nu⟩
  have hmul : a.norm.natAbs * b.norm.natAbs = p * p := by
    have h := congrArg (fun z : ZSqrt3 => z.norm.natAbs) hab
    rw [norm_natCast, norm_mul, Int.natAbs_mul, Int.natAbs_mul] at h
    simpa [Int.natAbs_natCast] using h.symm
  have ha_ne1 : a.norm.natAbs ≠ 1 := fun h =>
    ha_nu ((isUnit_iff_norm_eq_one a).mpr ((norm_natAbs_eq_one_iff a).mp h))
  have hb_ne1 : b.norm.natAbs ≠ 1 := fun h =>
    hb_nu ((isUnit_iff_norm_eq_one b).mpr ((norm_natAbs_eq_one_iff b).mp h))
  have ha_dvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, by rw [sq, hmul]⟩
  rcases (Nat.dvd_prime_pow hp).mp ha_dvd with ⟨k, hk2, hkeq⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · simp at hkeq; exact absurd hkeq ha_ne1
  · simp at hkeq; exact ⟨a, hkeq⟩
  · rw [hkeq, sq] at hmul
    have hb1 : b.norm.natAbs = 1 :=
      Nat.mul_left_cancel (Nat.mul_pos hp.pos hp.pos) (by rw [hmul, mul_one])
    exact absurd hb1 hb_ne1

/-- For `p % 12 = 11`, any `π ∈ ℤ[√3]` with `|π.norm| = p` has `π.norm = -p`. -/
lemma norm_eq_neg_of_mod_twelve_eq_eleven {π : ZSqrt3} {p : ℕ}
    (hmod : p % 12 = 11) (hnorm : π.norm.natAbs = p) : π.norm = -(p : ℤ) := by
  rcases Int.natAbs_eq_iff.mp hnorm with hpos | hneg
  · exfalso
    have h4 : π.norm % 4 = 3 := by rw [hpos]; omega
    exact norm_mod_four_ne_three π h4
  · exact hneg

/-- For `p % 12 = 1`, any `π ∈ ℤ[√3]` with `|π.norm| = p` has `π.norm = +p`. -/
lemma norm_eq_pos_of_mod_twelve_eq_one {π : ZSqrt3} {p : ℕ}
    (hmod : p % 12 = 1) (hnorm : π.norm.natAbs = p) : π.norm = (p : ℤ) := by
  rcases Int.natAbs_eq_iff.mp hnorm with hpos | hneg
  · exact hpos
  · exfalso
    have h4 : π.norm % 4 = 3 := by rw [hneg]; omega
    exact norm_mod_four_ne_three π h4

/-! ## Section 3: Pure-integer fundamental domains for `ℤ[√3]ˣ` -/

/-- Fundamental unit `ε = 2 + √3` of `ℤ[√3]`. -/
def eps : ZSqrt3 := ⟨2, 1⟩
/-- Inverse fundamental unit `ε⁻¹ = 2 - √3` of `ℤ[√3]`. -/
def epsInv : ZSqrt3 := ⟨2, -1⟩

lemma eps_norm : eps.norm = 1 := by decide
lemma epsInv_norm : epsInv.norm = 1 := by decide
lemma eps_mul_epsInv : eps * epsInv = 1 := by decide

/-- Any non-trivial unit `u = y + x√3` (`x ≠ 0`, `y² - 3x² = 1`) satisfies
`|x| < |y| ≤ 2|x|`. -/
private lemma unit_abs_bounds {u : ZSqrt3} (hu : u.norm = 1) (hx : u.x ≠ 0) :
    u.x.natAbs < u.y.natAbs ∧ u.y.natAbs ≤ 2 * u.x.natAbs := by
  have hsq : u.y * u.y = 3 * u.x * u.x + 1 := by unfold norm at hu; linarith
  have hsq_nat : u.y.natAbs * u.y.natAbs = 3 * (u.x.natAbs * u.x.natAbs) + 1 := by
    have h1 : (u.y * u.y).natAbs = (3 * u.x * u.x + 1).natAbs := congrArg Int.natAbs hsq
    have hx_nn : 0 ≤ u.x * u.x := mul_self_nonneg u.x
    have h3 : (3 * u.x * u.x + 1 : ℤ) = ((3 * (u.x.natAbs * u.x.natAbs) + 1 : ℕ) : ℤ) := by
      push_cast
      have habs : |u.x| * |u.x| = u.x * u.x := abs_mul_abs_self u.x
      linarith
    rw [Int.natAbs_mul, h3, Int.natAbs_natCast] at h1
    exact h1
  have hx1 : 1 ≤ u.x.natAbs := Int.natAbs_pos.mpr hx
  constructor
  · by_contra h
    push Not at h
    have hmul : u.y.natAbs * u.y.natAbs ≤ u.x.natAbs * u.x.natAbs := Nat.mul_le_mul h h
    omega
  · by_contra h
    push Not at h
    have hle : 2 * u.x.natAbs + 1 ≤ u.y.natAbs := h
    have hmul : (2 * u.x.natAbs + 1) * (2 * u.x.natAbs + 1) ≤ u.y.natAbs * u.y.natAbs :=
      Nat.mul_le_mul hle hle
    have h4 : 4 * (u.x.natAbs * u.x.natAbs) + 4 * u.x.natAbs + 1 ≤ u.y.natAbs * u.y.natAbs :=
      calc 4 * (u.x.natAbs * u.x.natAbs) + 4 * u.x.natAbs + 1
          = (2 * u.x.natAbs + 1) * (2 * u.x.natAbs + 1) := by ring
      _ ≤ u.y.natAbs * u.y.natAbs := hmul
    omega

/-- Negative-norm fundamental domain: `0 < z.x` and `-z.x < z.y < z.x`. -/
abbrev InDomNeg (z : ZSqrt3) : Prop :=
  0 < z.x ∧ -z.x < z.y ∧ z.y < z.x

/-- Positive-norm fundamental domain: `0 < w.y` and `-w.y < 3 * w.x < w.y`. -/
abbrev InDomPos (w : ZSqrt3) : Prop :=
  0 < w.y ∧ -w.y < 3 * w.x ∧ 3 * w.x < w.y

/-- Every `z ∈ ℤ[√3]` of odd negative norm `-n` has a unit associate in `InDomNeg`. -/
lemma exists_assoc_inDomNeg {n : ℕ} (hn_pos : 0 < n) (hn_odd : n % 2 = 1) :
    ∀ z : ZSqrt3, z.norm = -(n : ℤ) → ∃ u : ZSqrt3, u.norm = 1 ∧ InDomNeg (u * z) := by
  suffices ∀ k : ℕ, ∀ z : ZSqrt3, z.x.natAbs = k → z.norm = -(n : ℤ) →
      ∃ u : ZSqrt3, u.norm = 1 ∧ InDomNeg (u * z) by
    intro z hz; exact this z.x.natAbs z rfl hz
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hxk hnorm
    have hxz : z.x ≠ 0 := by
      intro hx0
      have : z.y * z.y = -(n : ℤ) := by unfold norm at hnorm; rw [hx0] at hnorm; linarith
      have : 0 ≤ z.y * z.y := mul_self_nonneg z.y
      omega
    -- Ensure `z.x > 0` by multiplying by `-1` if needed.
    suffices ∀ z₀ : ZSqrt3, z₀.x.natAbs = k → 0 < z₀.x → z₀.norm = -(n : ℤ) →
        ∃ u : ZSqrt3, u.norm = 1 ∧ InDomNeg (u * z₀) by
      rcases lt_or_gt_of_ne hxz with hxneg | hxpos
      · have hnz : (-z).norm = -(n : ℤ) := by rw [norm_neg]; exact hnorm
        have hkx : (-z).x.natAbs = k := by simp [hxk]
        rcases this (-z) hkx (by simp; omega) hnz with ⟨u, hu, hdom⟩
        refine ⟨-u, by rw [norm_neg]; exact hu, ?_⟩
        simpa [neg_mul, mul_neg] using hdom
      · exact this z hxk hxpos hnorm
    intro z₀ hxk₀ hxpos hnorm₀
    by_cases h1 : z₀.x ≤ z₀.y
    · have hne : z₀.y ≠ z₀.x := by
        intro heq
        have : -2 * (z₀.x * z₀.x) = -(n : ℤ) := by unfold norm at hnorm₀; rw [heq] at hnorm₀; linarith
        omega
      have hsq : z₀.y * z₀.y = 3 * z₀.x * z₀.x - (n : ℤ) := by unfold norm at hnorm₀; linarith
      have hlt2 : z₀.y < 2 * z₀.x := by
        by_contra h
        push Not at h
        nlinarith only [hsq, h, hxpos, hn_pos]
      set z' := epsInv * z₀
      have hz'x : z'.x = 2 * z₀.x - z₀.y := by simp [z', epsInv]; ring
      have hz'pos : 0 < z'.x := by omega
      have hz'lt : z'.x < z₀.x := by omega
      have hlt_nat : z'.x.natAbs < k := by rw [← hxk₀]; omega
      have hz'norm : z'.norm = -(n : ℤ) := by rw [norm_mul, epsInv_norm, one_mul, hnorm₀]
      rcases ih z'.x.natAbs hlt_nat z' rfl hz'norm with ⟨u', hu', hdom⟩
      refine ⟨u' * epsInv, by rw [norm_mul, hu', epsInv_norm, mul_one], ?_⟩
      simpa [z', mul_assoc] using hdom
    · by_cases h2 : z₀.y ≤ -z₀.x
      · have hne : z₀.y ≠ -z₀.x := by
          intro heq
          have : -2 * (z₀.x * z₀.x) = -(n : ℤ) := by unfold norm at hnorm₀; rw [heq] at hnorm₀; linarith
          omega
        have hsq : z₀.y * z₀.y = 3 * z₀.x * z₀.x - (n : ℤ) := by unfold norm at hnorm₀; linarith
        have hgt2 : -2 * z₀.x < z₀.y := by
          by_contra h
          push Not at h
          nlinarith only [hsq, h, hxpos, hn_pos]
        set z' := eps * z₀
        have hz'x : z'.x = 2 * z₀.x + z₀.y := by simp [z', eps]
        have hz'pos : 0 < z'.x := by omega
        have hz'lt : z'.x < z₀.x := by omega
        have hlt_nat : z'.x.natAbs < k := by rw [← hxk₀]; omega
        have hz'norm : z'.norm = -(n : ℤ) := by rw [norm_mul, eps_norm, one_mul, hnorm₀]
        rcases ih z'.x.natAbs hlt_nat z' rfl hz'norm with ⟨u', hu', hdom⟩
        refine ⟨u' * eps, by rw [norm_mul, hu', eps_norm, mul_one], ?_⟩
        simpa [z', mul_assoc] using hdom
      · refine ⟨1, norm_one, ?_⟩
        rw [one_mul]
        exact ⟨hxpos, by omega, by omega⟩

/-- Uniqueness in `InDomNeg`: two unit-associate elements in `InDomNeg` are equal. -/
lemma eq_of_assoc_inDomNeg {z₁ z₂ u : ZSqrt3}
    (h1 : InDomNeg z₁) (h2 : InDomNeg z₂) (hu : u.norm = 1) (heq : z₂ = u * z₁) :
    z₂ = z₁ := by
  have hux0 : u.x = 0 := by
    by_contra hux
    have ⟨hgt, hle⟩ := unit_abs_bounds hu hux
    have hy_eq : z₂.y = u.y * z₁.y + 3 * u.x * z₁.x := by rw [heq]; rfl
    have hx_eq : z₂.x = u.y * z₁.x + u.x * z₁.y := by rw [heq]; rfl
    have huy0 : u.y ≠ 0 := by intro h0; rw [h0] at hgt; simp at hgt
    rcases lt_or_gt_of_ne huy0 with huy_neg | huy_pos
    · rcases lt_or_gt_of_ne hux with hux_neg | hux_pos
      · -- `u.y < 0, u.x < 0`: `u.y < u.x < 0` → `z₂.x < 0`
        have hlt : u.y < u.x := by omega
        nlinarith only [hx_eq, h1.1, h1.2.1, h2.1, hlt, hux_neg]
      · -- `u.y < 0, u.x > 0`: `-u.y > u.x > 0` → `z₂.x < 0`
        have hlt : u.y + u.x < 0 := by omega
        nlinarith only [hx_eq, h1.1, h1.2.2, h2.1, hlt, hux_pos]
    · rcases lt_or_gt_of_ne hux with hux_neg | hux_pos
      · -- `u.y > 0, u.x < 0`: `-u.x < u.y ≤ -2 * u.x` → `z₂.y + z₂.x < 0`
        have hb1 : -u.x < u.y := by omega
        have hb2 : u.y ≤ -2 * u.x := by omega
        nlinarith only [hy_eq, hx_eq, h1.1, h1.2.2, h2.2.1, hb1, hb2]
      · -- `u.y > 0, u.x > 0`: `u.x < u.y ≤ 2 * u.x` → `z₂.y - z₂.x > 0`
        have hb1 : u.x < u.y := by omega
        have hb2 : u.y ≤ 2 * u.x := by omega
        nlinarith only [hy_eq, hx_eq, h1.1, h1.2.1, h2.2.2, hb1, hb2]
  have huy_sq : u.y * u.y = 1 := by unfold norm at hu; rw [hux0] at hu; linarith
  have huy1 : u.y = 1 ∨ u.y = -1 := sq_eq_one_iff.mp (by rw [sq]; exact huy_sq)
  rcases huy1 with h1' | hm1
  · have hu1 : u = 1 := ZSqrt3.ext h1' hux0
    rw [heq, hu1, one_mul]
  · exfalso
    have hx_eq : z₂.x = -z₁.x := by rw [heq, mul_x, hm1, hux0]; ring
    linarith [h1.1, h2.1]

/-- Every `w ∈ ℤ[√3]` of odd positive norm `+m` has a unit associate in `InDomPos`. -/
lemma exists_assoc_inDomPos {m : ℕ} (hm_pos : 0 < m) (hm_odd : m % 2 = 1) :
    ∀ w : ZSqrt3, w.norm = (m : ℤ) → ∃ u : ZSqrt3, u.norm = 1 ∧ InDomPos (u * w) := by
  suffices ∀ k : ℕ, ∀ w : ZSqrt3, w.y.natAbs = k → w.norm = (m : ℤ) →
      ∃ u : ZSqrt3, u.norm = 1 ∧ InDomPos (u * w) by
    intro w hw; exact this w.y.natAbs w rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hyk hnorm
    have hyz : w.y ≠ 0 := by
      intro hy0
      have : -3 * (w.x * w.x) = (m : ℤ) := by unfold norm at hnorm; rw [hy0] at hnorm; linarith
      have : 0 ≤ w.x * w.x := mul_self_nonneg w.x
      omega
    suffices ∀ w₀ : ZSqrt3, w₀.y.natAbs = k → 0 < w₀.y → w₀.norm = (m : ℤ) →
        ∃ u : ZSqrt3, u.norm = 1 ∧ InDomPos (u * w₀) by
      rcases lt_or_gt_of_ne hyz with hyneg | hypos
      · have hnw : (-w).norm = (m : ℤ) := by rw [norm_neg]; exact hnorm
        have hky : (-w).y.natAbs = k := by simp [hyk]
        rcases this (-w) hky (by simp; omega) hnw with ⟨u, hu, hdom⟩
        refine ⟨-u, by rw [norm_neg]; exact hu, ?_⟩
        simpa [neg_mul, mul_neg] using hdom
      · exact this w hyk hypos hnorm
    intro w₀ hyk₀ hypos hnorm₀
    by_cases h1 : w₀.y ≤ 3 * w₀.x
    · have hne : w₀.y ≠ 3 * w₀.x := by
        intro heq
        have : 6 * (w₀.x * w₀.x) = (m : ℤ) := by unfold norm at hnorm₀; rw [heq] at hnorm₀; linarith
        omega
      have hsq : 3 * (w₀.x * w₀.x) = w₀.y * w₀.y - (m : ℤ) := by unfold norm at hnorm₀; linarith
      have hlt2 : 3 * w₀.x < 2 * w₀.y := by
        by_contra h
        push Not at h
        nlinarith only [hsq, h, hypos, hm_pos]
      set w' := epsInv * w₀
      have hw'y : w'.y = 2 * w₀.y - 3 * w₀.x := by simp [w', epsInv]; ring
      have hw'pos : 0 < w'.y := by omega
      have hw'lt : w'.y < w₀.y := by omega
      have hlt_nat : w'.y.natAbs < k := by rw [← hyk₀]; omega
      have hw'norm : w'.norm = (m : ℤ) := by rw [norm_mul, epsInv_norm, one_mul, hnorm₀]
      rcases ih w'.y.natAbs hlt_nat w' rfl hw'norm with ⟨u', hu', hdom⟩
      refine ⟨u' * epsInv, by rw [norm_mul, hu', epsInv_norm, mul_one], ?_⟩
      simpa [w', mul_assoc] using hdom
    · by_cases h2 : 3 * w₀.x ≤ -w₀.y
      · have hne : 3 * w₀.x ≠ -w₀.y := by
          intro heq
          have hy : w₀.y = -(3 * w₀.x) := by linarith
          have : 6 * (w₀.x * w₀.x) = (m : ℤ) := by unfold norm at hnorm₀; rw [hy] at hnorm₀; linarith
          omega
        have hsq : 3 * (w₀.x * w₀.x) = w₀.y * w₀.y - (m : ℤ) := by unfold norm at hnorm₀; linarith
        have hgt2 : -2 * w₀.y < 3 * w₀.x := by
          by_contra h
          push Not at h
          nlinarith only [hsq, h, hypos, hm_pos]
        set w' := eps * w₀
        have hw'y : w'.y = 2 * w₀.y + 3 * w₀.x := by simp [w', eps]
        have hw'pos : 0 < w'.y := by omega
        have hw'lt : w'.y < w₀.y := by omega
        have hlt_nat : w'.y.natAbs < k := by rw [← hyk₀]; omega
        have hw'norm : w'.norm = (m : ℤ) := by rw [norm_mul, eps_norm, one_mul, hnorm₀]
        rcases ih w'.y.natAbs hlt_nat w' rfl hw'norm with ⟨u', hu', hdom⟩
        refine ⟨u' * eps, by rw [norm_mul, hu', eps_norm, mul_one], ?_⟩
        simpa [w', mul_assoc] using hdom
      · refine ⟨1, norm_one, ?_⟩
        rw [one_mul]
        exact ⟨hypos, by omega, by omega⟩

/-- Uniqueness in `InDomPos`: two unit-associate elements in `InDomPos` are equal. -/
lemma eq_of_assoc_inDomPos {w₁ w₂ u : ZSqrt3}
    (h1 : InDomPos w₁) (h2 : InDomPos w₂) (hu : u.norm = 1) (heq : w₂ = u * w₁) :
    w₂ = w₁ := by
  have hux0 : u.x = 0 := by
    by_contra hux
    have ⟨hgt, hle⟩ := unit_abs_bounds hu hux
    have hy_eq : w₂.y = u.y * w₁.y + u.x * (3 * w₁.x) := by rw [heq, mul_y]; ring
    have h3x_eq : 3 * w₂.x = u.y * (3 * w₁.x) + 3 * u.x * w₁.y := by rw [heq, mul_x]; ring
    have huy0 : u.y ≠ 0 := by intro h0; rw [h0] at hgt; simp at hgt
    rcases lt_or_gt_of_ne huy0 with huy_neg | huy_pos
    · rcases lt_or_gt_of_ne hux with hux_neg | hux_pos
      · have hlt : u.y < u.x := by omega
        nlinarith only [hy_eq, h1.1, h1.2.1, h2.1, hlt, hux_neg]
      · have hlt : u.y + u.x < 0 := by omega
        nlinarith only [hy_eq, h1.1, h1.2.2, h2.1, hlt, hux_pos]
    · rcases lt_or_gt_of_ne hux with hux_neg | hux_pos
      · have hb1 : -u.x < u.y := by omega
        have hb2 : u.y ≤ -2 * u.x := by omega
        nlinarith only [hy_eq, h3x_eq, h1.1, h1.2.2, h2.2.1, hb1, hb2]
      · have hb1 : u.x < u.y := by omega
        have hb2 : u.y ≤ 2 * u.x := by omega
        nlinarith only [hy_eq, h3x_eq, h1.1, h1.2.1, h2.2.2, hb1, hb2]
  have huy_sq : u.y * u.y = 1 := by unfold norm at hu; rw [hux0] at hu; linarith
  have huy1 : u.y = 1 ∨ u.y = -1 := sq_eq_one_iff.mp (by rw [sq]; exact huy_sq)
  rcases huy1 with h1' | hm1
  · have hu1 : u = 1 := ZSqrt3.ext h1' hux0
    rw [heq, hu1, one_mul]
  · exfalso
    have hy_eq : w₂.y = -w₁.y := by rw [heq, mul_y, hm1, hux0]; ring
    linarith [h1.1, h2.1]

end ZSqrt3

/-! ## Section 4: Atkin Form 3 solution set, fundamental domain finsets, and parity -/

/-- The finite set of positive integer pairs `(x, y)` with `x > y > 0` satisfying
`3 * x^2 - y^2 = n` (written as `3 * x^2 = n + y^2` in `ℕ`). -/
def atkinSolutions3m (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1 ∧ 3 * p.1 ^ 2 = n + p.2 ^ 2)

private def atkinCount3mGoY (n x y accY : ℕ) : ℕ :=
  if y ≥ x then accY
  else
    let accY' := if 3 * x * x = n + y * y then accY + 1 else accY
    atkinCount3mGoY n x (y + 1) accY'
termination_by x - y

private def atkinCount3mGoX (n x acc : ℕ) : ℕ :=
  if x = 0 ∨ 2 * x * x ≥ n then acc
  else atkinCount3mGoX n (x + 1) (atkinCount3mGoY n x 1 acc)
termination_by n - x
decreasing_by
  have h2x : x ≤ 2 * x * x :=
    calc x ≤ x * x := Nat.le_mul_self x
    _ ≤ 2 * (x * x) := by omega
    _ = 2 * x * x := by ring
  omega

/-- Computable count of solutions `(x, y)` with `x > y > 0` and `3 * x^2 - y^2 = n`. -/
def atkinCount3m (n : ℕ) : ℕ :=
  atkinCount3mGoX n 1 0

private lemma mem_atkinSolutions3m {n x y : ℕ} :
    (x, y) ∈ atkinSolutions3m n ↔ 1 ≤ x ∧ 1 ≤ y ∧ y < x ∧ 3 * x ^ 2 = n + y ^ 2 := by
  simp only [atkinSolutions3m, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hlt, heq⟩
    exact ⟨hx1, hy1, hlt, heq⟩
  · rintro ⟨hx1, hy1, hlt, heq⟩
    have hx2 : 2 * x ^ 2 ≤ n := by
      have : y ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (le_of_lt hlt) 2
      omega
    have hxle : x ≤ n := by
      have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x
      omega
    have hyle : y ≤ n := by omega
    exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, hyle⟩⟩, hlt, heq⟩

private lemma atkinCount3m_goY_spec (n x : ℕ) :
    ∀ k y accY, x - y = k →
      atkinCount3mGoY n x y accY =
        accY + ((Finset.Ico y x).filter (fun y' => 3 * x * x = n + y' * y')).card := by
  intro k
  induction k with
  | zero =>
    intro y accY hk
    unfold atkinCount3mGoY
    have hge : y ≥ x := by omega
    simp [hge]
  | succ k ih =>
    intro y accY hk
    unfold atkinCount3mGoY
    have hlt : ¬(y ≥ x) := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (y + 1) _ (by omega)]
    have hIco : Finset.Ico y x = insert y (Finset.Ico (y + 1) x) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : y ∉ Finset.Ico (y + 1) x := by simp [Finset.mem_Ico]
    rw [hIco, Finset.filter_insert]
    by_cases hcond : 3 * x * x = n + y * y
    · simp only [hcond, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
      omega
    · simp only [hcond, ↓reduceIte]

private lemma atkinCount3m_goX_spec (n : ℕ) :
    ∀ k x acc, 1 ≤ x → n - x = k →
      atkinCount3mGoX n x acc =
        acc + ((atkinSolutions3m n).filter (fun p => x ≤ p.1)).card := by
  intro k
  induction k with
  | zero =>
    intro x acc hx1 hk
    unfold atkinCount3mGoX
    have h2x : 2 * x * x ≥ n := by
      have hle : x ≤ x * x := Nat.le_mul_self x
      have : 2 * x * x = 2 * (x * x) := by ring
      omega
    have hstop : x = 0 ∨ 2 * x * x ≥ n := Or.inr h2x
    simp only [hstop, ↓reduceIte]
    have hempty : (atkinSolutions3m n).filter (fun p => x ≤ p.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x', y'⟩ hmem
      rw [Finset.mem_filter, mem_atkinSolutions3m] at hmem
      have h2x' : 2 * x' ^ 2 < n := by
        have : y' ^ 2 < x' ^ 2 := Nat.pow_lt_pow_left hmem.1.2.2.1 (by decide)
        omega
      have hx'lt : x' < x := by
        have : x' ≤ x' ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x'
        omega
      omega
    simp [hempty]
  | succ k ih =>
    intro x acc hx1 hk
    unfold atkinCount3mGoX
    by_cases hstop : x = 0 ∨ 2 * x * x ≥ n
    · simp only [hstop, ↓reduceIte]
      have h2x : 2 * x * x ≥ n := hstop.resolve_left (by omega)
      have hempty : (atkinSolutions3m n).filter (fun p => x ≤ p.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨x', y'⟩ hmem
        rw [Finset.mem_filter, mem_atkinSolutions3m] at hmem
        have hlt_sq : y' ^ 2 < x' ^ 2 := Nat.pow_lt_pow_left hmem.1.2.2.1 (by decide)
        have h2x' : 2 * x' * x' < n := by
          have : 2 * x' * x' = 2 * x' ^ 2 := by ring
          omega
        have hle_sq : 2 * x * x ≤ 2 * x' * x' := by
          have hmul : x * x ≤ x' * x' := Nat.mul_le_mul hmem.2 hmem.2
          have h1 : 2 * x * x = 2 * (x * x) := by ring
          have h2 : 2 * x' * x' = 2 * (x' * x') := by ring
          omega
        omega
      simp [hempty]
    · simp only [hstop, ↓reduceIte]
      rw [ih (x + 1) _ (by omega) (by omega), atkinCount3m_goY_spec n x (x - 1) 1 acc rfl]
      have hdisj : Disjoint
          ((atkinSolutions3m n).filter (fun p => p.1 = x))
          ((atkinSolutions3m n).filter (fun p => x + 1 ≤ p.1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      have hunion : (atkinSolutions3m n).filter (fun p => x ≤ p.1) =
          (atkinSolutions3m n).filter (fun p => p.1 = x) ∪
          (atkinSolutions3m n).filter (fun p => x + 1 ≤ p.1) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hp, hle⟩
          by_cases heq : p.1 = x
          · exact Or.inl ⟨hp, heq⟩
          · exact Or.inr ⟨hp, by omega⟩
        · rintro (⟨hp, heq⟩ | ⟨hp, hge⟩)
          · exact ⟨hp, by omega⟩
          · exact ⟨hp, by omega⟩
      have hrow : ((Finset.Ico 1 x).filter (fun y' => 3 * x * x = n + y' * y')).card =
          ((atkinSolutions3m n).filter (fun p => p.1 = x)).card := by
        refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_Ico] at hy ⊢
          rw [mem_atkinSolutions3m]
          refine ⟨⟨hx1, hy.1.1, hy.1.2, ?_⟩, trivial⟩
          linarith [sq x, sq y]
        · intro y₁ _ y₂ _ heq
          exact (Prod.mk.inj heq).2
        · rintro ⟨x', y'⟩ hmem
          rw [Finset.mem_filter, mem_atkinSolutions3m] at hmem
          rcases hmem with ⟨⟨_, hy1, hlt, heq⟩, rfl⟩
          refine ⟨y', ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨⟨hy1, hlt⟩, by linarith [sq x', sq y']⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hrow]
      omega

/-- Exact bridge: `atkinCount3m n` equals `(atkinSolutions3m n).card` for every `n : ℕ`. -/
theorem atkinCount3m_eq_card (n : ℕ) : atkinCount3m n = (atkinSolutions3m n).card := by
  unfold atkinCount3m
  rw [atkinCount3m_goX_spec n (n - 1) 1 0 le_rfl rfl, zero_add]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, mem_atkinSolutions3m, and_iff_left_iff_imp]
  exact fun h => h.1

/-- Any finite set with a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_invol {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinvol : ∀ x ∈ s, f (f x) = x)
    (hfpf : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hempty : s = ∅
    · subst hempty; exact ⟨0, by simp [← hcard]⟩
    · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      have hfa : f a ∈ s := hmem a ha
      have hne : f a ≠ a := hfpf a ha
      let pair : Finset α := {a, f a}
      let s' : Finset α := s \ pair
      have hpair_sub : pair ⊆ s := by
        intro x hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hfa
      have hpair_card : pair.card = 2 := Finset.card_pair hne.symm
      have hs'_card : s'.card + 2 = s.card := by
        have h := Finset.card_sdiff_add_card_eq_card hpair_sub
        rw [hpair_card] at h
        exact h
      have hs'_lt : s'.card < k := by omega
      have hmem' : ∀ x ∈ s', f x ∈ s' := by
        intro x hx
        simp only [s', Finset.mem_sdiff, pair, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        refine ⟨hmem x hx.1, ?_⟩
        rintro (hxa | hxfa)
        · have := congrArg f hxa
          rw [hinvol x hx.1] at this
          exact hx.2 (Or.inr this)
        · have := congrArg f hxfa
          rw [hinvol x hx.1, hinvol a ha] at this
          exact hx.2 (Or.inl this)
      have heven' : Even s'.card := ih s'.card hs'_lt s' hmem'
        (fun x hx => hinvol x (Finset.mem_sdiff.mp hx).1)
        (fun x hx => hfpf x (Finset.mem_sdiff.mp hx).1) rfl
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- Finite set of all `z ∈ ℤ[√3]` in the negative-norm fundamental domain `InDomNeg`
with `z.norm = -n`. -/
private def domNeg (n : ℕ) : Finset ZSqrt3 :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).image
    (fun p => (⟨p.1, p.2⟩ : ZSqrt3))).filter
    (fun z => z.norm = -(n : ℤ) ∧ ZSqrt3.InDomNeg z)

private lemma mem_domNeg {n : ℕ} {z : ZSqrt3} :
    z ∈ domNeg n ↔ z.norm = -(n : ℤ) ∧ ZSqrt3.InDomNeg z := by
  simp only [domNeg, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hnorm, hdom⟩
    refine ⟨⟨(z.y, z.x), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩, hnorm, hdom⟩
    all_goals
      have hx_pos : 1 ≤ z.x := by linarith [hdom.1]
      have hsq : 3 * (z.x * z.x) - z.y * z.y = (n : ℤ) := by unfold ZSqrt3.norm at hnorm; linarith
      have hy_lt : z.y * z.y < z.x * z.x := by nlinarith only [hdom.2.1, hdom.2.2]
      have hxle : z.x ≤ (n : ℤ) := by nlinarith only [hsq, hy_lt, hx_pos]
      linarith [hdom.2.1, hdom.2.2]

/-- Finite set of all `w ∈ ℤ[√3]` in the positive-norm fundamental domain `InDomPos`
with `w.norm = +m`. -/
private def domPos (m : ℕ) : Finset ZSqrt3 :=
  ((Finset.Icc (1 : ℤ) (2 * (m : ℤ)) ×ˢ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))).image
    (fun p => (⟨p.1, p.2⟩ : ZSqrt3))).filter
    (fun w => w.norm = (m : ℤ) ∧ ZSqrt3.InDomPos w)

private lemma mem_domPos {m : ℕ} {w : ZSqrt3} :
    w ∈ domPos m ↔ w.norm = (m : ℤ) ∧ ZSqrt3.InDomPos w := by
  simp only [domPos, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hnorm, hdom⟩
    refine ⟨⟨(w.y, w.x), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩, hnorm, hdom⟩
    all_goals
      have hy_pos : 1 ≤ w.y := by linarith [hdom.1]
      have hsq : w.y * w.y - 3 * (w.x * w.x) = (m : ℤ) := by unfold ZSqrt3.norm at hnorm; linarith
      have h9x : 9 * (w.x * w.x) < w.y * w.y := by nlinarith only [hdom.2.1, hdom.2.2]
      have h2y2 : 2 * (w.y * w.y) < 3 * (m : ℤ) := by linarith
      have hyle : w.y ≤ 2 * (m : ℤ) := by nlinarith only [h2y2, hy_pos]
      linarith [hdom.2.1, hdom.2.2]

/-- When `3 ∤ n`, every `z ∈ domNeg n` has `z.y ≠ 0`, yielding the exact 2-to-1 relation
`(domNeg n).card = 2 * (atkinSolutions3m n).card`. -/
private lemma domNeg_card_eq_two_mul_atkin {n : ℕ} (hn3 : n % 3 ≠ 0) :
    (domNeg n).card = 2 * (atkinSolutions3m n).card := by
  let f : Bool × (ℕ × ℕ) → ZSqrt3 :=
    fun ⟨b, x, y⟩ => ⟨if b then (y : ℤ) else -(y : ℤ), (x : ℤ)⟩
  have hcard : ((Finset.univ : Finset Bool) ×ˢ atkinSolutions3m n).card = (domNeg n).card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · rintro ⟨b, x, y⟩ ha
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3m] at ha
      rw [mem_domNeg]
      have hcast : 3 * ((x : ℤ) * (x : ℤ)) = (n : ℤ) + (y : ℤ) * (y : ℤ) := by
        have := congrArg (Nat.cast : ℕ → ℤ) ha.2.2.2
        push_cast at this; linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold ZSqrt3.norm; dsimp only [f]; split_ifs <;> linarith
      · dsimp only [f]; omega
      · dsimp only [f]; split_ifs <;> omega
      · dsimp only [f]; split_ifs <;> omega
    · rintro ⟨b₁, x₁, y₁⟩ ha₁ ⟨b₂, x₂, y₂⟩ ha₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3m] at ha₁ ha₂
      have hy_eq := congrArg ZSqrt3.y heq
      have hx_eq := congrArg ZSqrt3.x heq
      dsimp only [f] at hy_eq hx_eq
      have hx : x₁ = x₂ := Int.ofNat.inj hx_eq
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy_eq
      · have hy : y₁ = y₂ := by omega
        subst hx; subst hy; rfl
      · omega
      · omega
      · have hy : y₁ = y₂ := by omega
        subst hx; subst hy; rfl
    · intro z hz
      rw [mem_domNeg] at hz
      rcases hz with ⟨hnorm, hxpos, hylt1, hylt2⟩
      have hy_ne : z.y ≠ 0 := by
        intro h0
        have : -3 * (z.x * z.x) = -(n : ℤ) := by unfold ZSqrt3.norm at hnorm; rw [h0] at hnorm; linarith
        omega
      set x := z.x.natAbs
      set y := z.y.natAbs
      have hx_eq : (x : ℤ) = z.x := Int.natAbs_of_nonneg (by omega)
      have hx1 : 1 ≤ x := by omega
      have hy1 : 1 ≤ y := Int.natAbs_pos.mpr hy_ne
      have hylt : y < x := by omega
      have h3x : 3 * x ^ 2 = n + y ^ 2 := by
        have hcast : ((3 * x ^ 2 : ℕ) : ℤ) = ((n + y ^ 2 : ℕ) : ℤ) := by
          push_cast
          have hysq : (y : ℤ) ^ 2 = z.y * z.y := by
            rw [sq, Int.natCast_natAbs, abs_mul_abs_self]
          unfold ZSqrt3.norm at hnorm
          rw [hx_eq, hysq]
          linarith
        exact Int.ofNat.inj hcast
      refine ⟨(decide (0 < z.y), x, y), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3m]
        exact ⟨hx1, hy1, hylt, h3x⟩
      · ext
        · dsimp only [f]
          by_cases hypos : 0 < z.y
          · simp only [decide_eq_true_eq, hypos, ↓reduceIte]
            exact Int.natAbs_of_nonneg (by omega)
          · simp only [decide_eq_true_eq, hypos, ↓reduceIte]
            have : (y : ℤ) = -z.y := Int.ofNat_natAbs_of_nonpos (by omega)
            omega
        · exact hx_eq
  rw [← hcard, Finset.card_product]
  simp

/-- For `3 ∤ m`, `(domNeg m).card` is always even via the fixed-point-free involution `⟨y, x⟩ ↦ ⟨-y, x⟩`. -/
private lemma domNeg_card_even {m : ℕ} (hm3 : m % 3 ≠ 0) : Even (domNeg m).card := by
  refine even_card_of_fpf_invol (domNeg m) (fun z => ⟨-z.y, z.x⟩) ?_ ?_ ?_
  · intro z hz
    rw [mem_domNeg] at hz ⊢
    refine ⟨?_, hz.2.1, ?_, ?_⟩
    · unfold ZSqrt3.norm at hz ⊢; linarith [hz.1]
    · dsimp only; linarith [hz.2.2.2]
    · dsimp only; linarith [hz.2.2.1]
  · intro z _; ext <;> simp
  · intro z hz heq
    rw [mem_domNeg] at hz
    have hy0 : z.y = 0 := by
      have := congrArg ZSqrt3.y heq; dsimp only at this; omega
    have hnorm := hz.1
    unfold ZSqrt3.norm at hnorm
    rw [hy0] at hnorm
    have h3 : (m : ℤ) = 3 * (z.x * z.x) := by linarith
    omega

/-- For squarefree `m ≥ 2`, `(domPos m).card` is always even via conjugation `⟨y, x⟩ ↦ ⟨y, -x⟩`. -/
private lemma domPos_card_even {m : ℕ} (hm2 : 2 ≤ m) (hsq : Squarefree m) : Even (domPos m).card := by
  refine even_card_of_fpf_invol (domPos m) ZSqrt3.conj ?_ ?_ ?_
  · intro w hw
    rw [mem_domPos] at hw ⊢
    refine ⟨by rw [ZSqrt3.norm_conj]; exact hw.1, hw.2.1, ?_, ?_⟩
    · simp only [ZSqrt3.conj_y, ZSqrt3.conj_x]; linarith [hw.2.2.2]
    · simp only [ZSqrt3.conj_y, ZSqrt3.conj_x]; linarith [hw.2.2.1]
  · intro w _; exact ZSqrt3.conj_conj w
  · intro w hw heq
    rw [mem_domPos] at hw
    have hx0 : w.x = 0 := by
      have := congrArg ZSqrt3.x heq; simp only [ZSqrt3.conj_x] at this; omega
    have hysq : w.y.natAbs * w.y.natAbs = m := by
      have h1 : w.y * w.y = (m : ℤ) := by
        have := hw.1; unfold ZSqrt3.norm at this; rw [hx0] at this; linarith
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
      exact h2
    have hu : IsUnit w.y.natAbs := hsq w.y.natAbs ⟨1, by linarith⟩
    have h1 : w.y.natAbs = 1 := Nat.isUnit_iff.mp hu
    rw [h1] at hysq
    omega

/-- Unique canonical representative in `InDomNeg` for any `z` of odd negative norm `-n`. -/
private noncomputable def reduceDomNeg {n : ℕ} (hn_pos : 0 < n) (hn_odd : n % 2 = 1)
    (z : ZSqrt3) (hz : z.norm = -(n : ℤ)) : ZSqrt3 :=
  (Classical.choose (ZSqrt3.exists_assoc_inDomNeg hn_pos hn_odd z hz)) * z

private lemma reduceDomNeg_spec {n : ℕ} (hn_pos : 0 < n) (hn_odd : n % 2 = 1)
    (z : ZSqrt3) (hz : z.norm = -(n : ℤ)) :
    (reduceDomNeg hn_pos hn_odd z hz) ∈ domNeg n ∧
    ∃ u : ZSqrt3, u.norm = 1 ∧ reduceDomNeg hn_pos hn_odd z hz = u * z := by
  have hch := Classical.choose_spec (ZSqrt3.exists_assoc_inDomNeg hn_pos hn_odd z hz)
  refine ⟨mem_domNeg.mpr ⟨?_, hch.2⟩, _, hch.1, rfl⟩
  unfold reduceDomNeg
  rw [ZSqrt3.norm_mul, hch.1, one_mul, hz]

private lemma reduceDomNeg_eq_iff {n : ℕ} (hn_pos : 0 < n) (hn_odd : n % 2 = 1)
    {z₁ z₂ : ZSqrt3} (hz₁ : z₁.norm = -(n : ℤ)) (hz₂ : z₂.norm = -(n : ℤ)) :
    reduceDomNeg hn_pos hn_odd z₁ hz₁ = reduceDomNeg hn_pos hn_odd z₂ hz₂ ↔
      ∃ u : ZSqrt3, u.norm = 1 ∧ z₁ = u * z₂ := by
  have hs₁ := reduceDomNeg_spec hn_pos hn_odd z₁ hz₁
  have hs₂ := reduceDomNeg_spec hn_pos hn_odd z₂ hz₂
  rcases hs₁ with ⟨hmem₁, u₁, hu₁, heq₁⟩
  rcases hs₂ with ⟨hmem₂, u₂, hu₂, heq₂⟩
  constructor
  · intro h
    refine ⟨u₁.conj * u₂, by rw [ZSqrt3.norm_mul, ZSqrt3.norm_conj, hu₁, hu₂, mul_one], ?_⟩
    have hmul : u₁ * z₁ = u₂ * z₂ := by rw [← heq₁, ← heq₂, h]
    calc
      z₁ = 1 * z₁ := (one_mul z₁).symm
      _ = (u₁.conj * u₁) * z₁ := by
        rw [mul_comm u₁.conj u₁, ZSqrt3.mul_conj, hu₁]; rfl
      _ = u₁.conj * (u₁ * z₁) := mul_assoc _ _ _
      _ = u₁.conj * (u₂ * z₂) := by rw [hmul]
      _ = (u₁.conj * u₂) * z₂ := (mul_assoc _ _ _).symm
  · rintro ⟨u, hu, hz⟩
    have hdom₁ := (mem_domNeg.mp hmem₁).2
    have hdom₂ := (mem_domNeg.mp hmem₂).2
    have hassoc : reduceDomNeg hn_pos hn_odd z₁ hz₁ =
        (u₁ * u * u₂.conj) * reduceDomNeg hn_pos hn_odd z₂ hz₂ := by
      rw [heq₁, heq₂, hz]
      have hu₂_inv : u₂.conj * u₂ = 1 := by
        rw [mul_comm, ZSqrt3.mul_conj, hu₂]; rfl
      calc
        u₁ * (u * z₂) = (u₁ * u) * (1 * z₂) := by rw [one_mul, mul_assoc]
        _ = (u₁ * u) * ((u₂.conj * u₂) * z₂) := by rw [hu₂_inv]
        _ = (u₁ * u * u₂.conj) * (u₂ * z₂) := by ring
    exact ZSqrt3.eq_of_assoc_inDomNeg hdom₂ hdom₁
      (by rw [ZSqrt3.norm_mul, ZSqrt3.norm_mul, ZSqrt3.norm_conj, hu₁, hu, hu₂]; ring)
      hassoc

/-- Unique canonical representative in `InDomPos` for any `w` of odd positive norm `+m`. -/
private noncomputable def reduceDomPos {m : ℕ} (hm_pos : 0 < m) (hm_odd : m % 2 = 1)
    (w : ZSqrt3) (hw : w.norm = (m : ℤ)) : ZSqrt3 :=
  (Classical.choose (ZSqrt3.exists_assoc_inDomPos hm_pos hm_odd w hw)) * w

private lemma reduceDomPos_spec {m : ℕ} (hm_pos : 0 < m) (hm_odd : m % 2 = 1)
    (w : ZSqrt3) (hw : w.norm = (m : ℤ)) :
    (reduceDomPos hm_pos hm_odd w hw) ∈ domPos m ∧
    ∃ u : ZSqrt3, u.norm = 1 ∧ reduceDomPos hm_pos hm_odd w hw = u * w := by
  have hch := Classical.choose_spec (ZSqrt3.exists_assoc_inDomPos hm_pos hm_odd w hw)
  refine ⟨mem_domPos.mpr ⟨?_, hch.2⟩, _, hch.1, rfl⟩
  unfold reduceDomPos
  rw [ZSqrt3.norm_mul, hch.1, one_mul, hw]

/-! ## Section 5: Sieve of Atkin — Theorem 6.3 -/

/-- **Atkin Form 3 (Prime Case)**: every prime `p ≡ 11 (mod 12)` has **exactly one**
solution `(x, y)` with `x > y > 0` to `3 * x^2 - y^2 = p`. -/
theorem atkin_3x2_sub_y2_prime {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 11) :
    (atkinSolutions3m p).card = 1 := by
  have hp_odd : p % 2 = 1 := by omega
  have hp3 : p % 3 ≠ 0 := by omega
  obtain ⟨π₀, hπ₀_abs⟩ := ZSqrt3.exists_norm_abs_eq_prime hp (Or.inr hmod)
  have hπ₀_norm : π₀.norm = -(p : ℤ) :=
    ZSqrt3.norm_eq_neg_of_mod_twelve_eq_eleven hmod hπ₀_abs
  set z₀ := reduceDomNeg hp.pos hp_odd π₀ hπ₀_norm
  have hz₀_mem : z₀ ∈ domNeg p := (reduceDomNeg_spec hp.pos hp_odd π₀ hπ₀_norm).1
  have hz₀_norm : z₀.norm = -(p : ℤ) := (mem_domNeg.mp hz₀_mem).1
  have hz₀_dom : ZSqrt3.InDomNeg z₀ := (mem_domNeg.mp hz₀_mem).2
  have hz₀_prime : Prime z₀ :=
    ZSqrt3.prime_of_norm_abs_prime hp (by rw [hz₀_norm, Int.natAbs_neg, Int.natAbs_natCast])
  set z₁ : ZSqrt3 := -z₀.conj
  have hz₁_mem : z₁ ∈ domNeg p := by
    rw [mem_domNeg]
    refine ⟨by simp [z₁, hz₀_norm], ?_, ?_, ?_⟩
    · simp [z₁, hz₀_dom.1]
    · simp only [z₁, ZSqrt3.neg_y, ZSqrt3.conj_y, ZSqrt3.neg_x, ZSqrt3.conj_x, neg_neg]
      linarith [hz₀_dom.2.2]
    · simp only [z₁, ZSqrt3.neg_y, ZSqrt3.conj_y, ZSqrt3.neg_x, ZSqrt3.conj_x, neg_neg]
      linarith [hz₀_dom.2.1]
  have hz₁_dom : ZSqrt3.InDomNeg z₁ := (mem_domNeg.mp hz₁_mem).2
  have hz₁_ne : z₀ ≠ z₁ := by
    intro heq
    have hy := congrArg ZSqrt3.y heq
    simp only [z₁, ZSqrt3.neg_y, ZSqrt3.conj_y] at hy
    have hy0 : z₀.y = 0 := by omega
    unfold ZSqrt3.norm at hz₀_norm
    rw [hy0] at hz₀_norm
    have h3 : (p : ℤ) = 3 * (z₀.x * z₀.x) := by linarith
    omega
  have hdom_eq : domNeg p = {z₀, z₁} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      have hz_norm : z.norm = -(p : ℤ) := (mem_domNeg.mp hz).1
      have hz_dom : ZSqrt3.InDomNeg z := (mem_domNeg.mp hz).2
      have hdvd_prod : z₀ ∣ z * z.conj := by
        refine ⟨z₀.conj, ?_⟩
        rw [ZSqrt3.mul_conj, ZSqrt3.mul_conj, hz_norm, hz₀_norm]
      rcases hz₀_prime.dvd_or_dvd hdvd_prod with ⟨u, hu⟩ | ⟨u, hu⟩
      · left
        have hu_abs : u.norm.natAbs = 1 := by
          have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hu
          rw [ZSqrt3.norm_mul, Int.natAbs_mul, hz_norm, hz₀_norm, Int.natAbs_neg,
            Int.natAbs_natCast] at h
          exact Nat.mul_left_cancel hp.pos (by rw [mul_one]; exact h.symm)
        have hu1 : u.norm = 1 := (ZSqrt3.norm_natAbs_eq_one_iff u).mp hu_abs
        exact ZSqrt3.eq_of_assoc_inDomNeg hz₀_dom hz_dom hu1 (by rw [hu, mul_comm])
      · right
        have hconj := congrArg ZSqrt3.conj hu
        rw [ZSqrt3.conj_conj, ZSqrt3.conj_mul] at hconj
        have hz_eq : z = (-u.conj) * z₁ := by
          simp only [z₁, neg_mul, mul_neg, neg_neg]
          rw [hconj, mul_comm]
        have hu_abs : (-u.conj).norm.natAbs = 1 := by
          have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hz_eq
          rw [ZSqrt3.norm_mul, Int.natAbs_mul, hz_norm, (mem_domNeg.mp hz₁_mem).1,
            Int.natAbs_neg, Int.natAbs_natCast] at h
          exact Nat.mul_right_cancel hp.pos (by rw [one_mul]; exact h.symm)
        have hu1 : (-u.conj).norm = 1 := (ZSqrt3.norm_natAbs_eq_one_iff _).mp hu_abs
        exact ZSqrt3.eq_of_assoc_inDomNeg hz₁_dom hz_dom hu1 hz_eq
    · rintro (rfl | rfl)
      · exact hz₀_mem
      · exact hz₁_mem
  have hcard2 : (domNeg p).card = 2 := by
    rw [hdom_eq, Finset.card_pair hz₁_ne]
  have h2 := domNeg_card_eq_two_mul_atkin hp3
  omega

/-- **Atkin Form 3 (Squarefree Composite Case)**: for any squarefree composite `n ≥ 2`
with `n % 12 = 11`, the number of solutions `(x, y)` with `x > y > 0` to `3 * x^2 - y^2 = n`
is **even**. -/
theorem atkin_3x2_sub_y2_composite {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n)
    (hmod : n % 12 = 11) (hcomp : ¬n.Prime) :
    Even (atkinSolutions3m n).card := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  have hn_pos : 0 < n := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn3 : n % 3 ≠ 0 := by omega
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpm; omega
    have hm1 : m ≠ 1 := fun h1 => hcomp (by rw [h1, mul_one] at hpm; exact hpm ▸ hp)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hm0) hm1.symm
  have hm_pos : 0 < m := by omega
  have hpcop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm_dvd
    rcases hpm_dvd with ⟨c, hc⟩
    have hp2 : p * p ∣ n := ⟨c, by rw [← hpm, hc]; ring⟩
    exact hp.not_isUnit (hsq p hp2)
  have hsq_m : Squarefree m := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpm]⟩
  have hp5 : 5 ≤ p := by
    have h2 : ¬(2 ∣ p) := fun hd => by
      have : 2 ∣ n := dvd_trans hd hpn; omega
    have h3 : ¬(3 ∣ p) := fun hd => by
      have : 3 ∣ n := dvd_trans hd hpn; omega
    have h4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by norm_num)
    have := hp.two_le
    omega
  have hp_mod_cases : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    have h2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with hp2 | ho
      · omega
      · exact ho
    have h3 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hpn
      omega
    omega
  have hm_odd : m % 2 = 1 := by
    by_contra h
    have h2m : 2 ∣ m := by omega
    have h2n : 2 ∣ n := dvd_trans h2m ⟨p, by rw [mul_comm, hpm]⟩
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h0) ⟨p, by rw [mul_comm, hpm]⟩
    omega
  rcases hp_mod_cases with hp1 | hp5_7 | hp5_7 | hp11
  · -- Case 1: `p % 12 = 1`, so `p` splits with `π₀.norm = +p` and `m % 12 = 11`.
    obtain ⟨π₀, hπ₀_abs⟩ := ZSqrt3.exists_norm_abs_eq_prime hp (Or.inl hp1)
    have hπ₀_norm : π₀.norm = (p : ℤ) :=
      ZSqrt3.norm_eq_pos_of_mod_twelve_eq_one hp1 hπ₀_abs
    have hπ₀_prime : Prime π₀ := ZSqrt3.prime_of_norm_abs_prime hp hπ₀_abs
    have hπ₀_ne : π₀ ≠ 0 := hπ₀_prime.ne_zero
    have hπ₀c_ne : π₀.conj ≠ 0 := fun h => hπ₀_ne (by rw [← ZSqrt3.conj_conj π₀, h]; rfl)
    have hnot_dvd : ¬(π₀ ∣ π₀.conj) := ZSqrt3.not_dvd_conj_of_norm_abs_prime hp hp5 hπ₀_abs
    have hnot_dvd_rev : ¬(π₀.conj ∣ π₀) := by
      rintro ⟨c, hc⟩
      apply hnot_dvd
      refine ⟨c.conj, ?_⟩
      have := congrArg ZSqrt3.conj hc
      simpa [ZSqrt3.conj_conj, ZSqrt3.conj_mul] using this
    let α : Bool → ZSqrt3 := fun b => if b then π₀.conj else π₀
    have hα_norm : ∀ b, (α b).norm = (p : ℤ) := by
      intro b; cases b <;> simp [α, ZSqrt3.norm_conj, hπ₀_norm]
    have hprod_norm : ∀ (b : Bool) (w : ZSqrt3), w ∈ domNeg m →
        (α b * w).norm = -(n : ℤ) := by
      intro b w hw
      rw [ZSqrt3.norm_mul, hα_norm, (mem_domNeg.mp hw).1]
      have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
      push_cast at hcast; linarith
    have hbij : ((Finset.univ : Finset Bool) ×ˢ domNeg m).card = (domNeg n).card := by
      refine Finset.card_bij
        (fun a ha => reduceDomNeg hn_pos hn_odd (α a.1 * a.2)
          (hprod_norm a.1 a.2 (Finset.mem_product.mp ha).2)) ?_ ?_ ?_
      · intro a ha
        exact (reduceDomNeg_spec hn_pos hn_odd _ _).1
      · rintro ⟨b₁, w₁⟩ ha₁ ⟨b₂, w₂⟩ ha₂ heq
        have hw₁ := (Finset.mem_product.mp ha₁).2
        have hw₂ := (Finset.mem_product.mp ha₂).2
        rw [reduceDomNeg_eq_iff] at heq
        rcases heq with ⟨u, hu, hmul_eq⟩
        by_cases hb : b₁ = b₂
        · subst hb
          have hα_ne : α b₁ ≠ 0 := by cases b₁ <;> [exact hπ₀_ne; exact hπ₀c_ne]
          have hw_eq : w₁ = u * w₂ :=
            mul_left_cancel₀ hα_ne (by rw [hmul_eq]; ring)
          have hw12 := ZSqrt3.eq_of_assoc_inDomNeg (mem_domNeg.mp hw₂).2 (mem_domNeg.mp hw₁).2 hu hw_eq
          exact Prod.ext rfl hw12
        · exfalso
          cases b₁ <;> cases b₂
          · exact hb rfl
          · -- `π₀ * w₁ = u * (π₀.conj * w₂)` → `π₀ ∣ π₀.conj * w₂` → `π₀ ∣ w₂` → `p ∣ m`
            simp only [α, Bool.false_eq_true, ↓reduceIte] at hmul_eq
            have hdvd : π₀ ∣ π₀.conj * w₂ := ⟨u.conj * w₁, by
              have hinv : u.conj * u = 1 := by rw [mul_comm, ZSqrt3.mul_conj, hu]; rfl
              calc
                π₀.conj * w₂ = 1 * (π₀.conj * w₂) := (one_mul _).symm
                _ = (u.conj * u) * (π₀.conj * w₂) := by rw [hinv]
                _ = u.conj * (u * (π₀.conj * w₂)) := by ring
                _ = u.conj * (π₀ * w₁) := by rw [← hmul_eq]
                _ = π₀ * (u.conj * w₁) := by ring⟩
            rcases hπ₀_prime.dvd_or_dvd hdvd with h1 | ⟨c, hc⟩
            · exact hnot_dvd h1
            · have hpm_dvd : p ∣ m := by
                have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hc
                rw [ZSqrt3.norm_mul, Int.natAbs_mul, hπ₀_abs, (mem_domNeg.mp hw₂).1,
                  Int.natAbs_neg, Int.natAbs_natCast] at h
                exact ⟨c.norm.natAbs, h⟩
              exact hp.not_dvd_one (hpcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)
          · -- `π₀.conj * w₁ = u * (π₀ * w₂)` → `π₀ ∣ π₀.conj * w₁` → `π₀ ∣ w₁` → `p ∣ m`
            simp only [α, Bool.false_eq_true, ↓reduceIte] at hmul_eq
            have hdvd : π₀ ∣ π₀.conj * w₁ := ⟨u * w₂, by rw [hmul_eq]; ring⟩
            rcases hπ₀_prime.dvd_or_dvd hdvd with h1 | ⟨c, hc⟩
            · exact hnot_dvd h1
            · have hpm_dvd : p ∣ m := by
                have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hc
                rw [ZSqrt3.norm_mul, Int.natAbs_mul, hπ₀_abs, (mem_domNeg.mp hw₁).1,
                  Int.natAbs_neg, Int.natAbs_natCast] at h
                exact ⟨c.norm.natAbs, h⟩
              exact hp.not_dvd_one (hpcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)
          · exact hb rfl
      · intro z hz
        have hz_norm : z.norm = -(n : ℤ) := (mem_domNeg.mp hz).1
        have hz_dom : ZSqrt3.InDomNeg z := (mem_domNeg.mp hz).2
        have hdvd_prod : π₀ ∣ z * z.conj := by
          refine ⟨π₀.conj * (-(m : ZSqrt3)), ?_⟩
          rw [ZSqrt3.mul_conj, hz_norm, ← mul_assoc, ZSqrt3.mul_conj, hπ₀_norm]
          ext
          · simp only [ZSqrt3.mul_y, ZSqrt3.intCast_y, ZSqrt3.intCast_x, ZSqrt3.neg_y,
              ZSqrt3.neg_x, ZSqrt3.natCast_y, ZSqrt3.natCast_x, mul_zero, neg_zero, add_zero]
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast; linarith
          · simp
        rcases hπ₀_prime.dvd_or_dvd hdvd_prod with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw_norm : w.norm = -(m : ℤ) := by
            have h1 := congrArg ZSqrt3.norm hw
            rw [ZSqrt3.norm_mul, hz_norm, hπ₀_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast
            exact mul_left_cancel₀ hp0 (by linarith)
          set w₀ := reduceDomNeg hm_pos hm_odd w hw_norm
          have ⟨hw₀_mem, u, hu, hw₀_eq⟩ := reduceDomNeg_spec hm_pos hm_odd w hw_norm
          refine ⟨(false, w₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw₀_mem⟩, ?_⟩
          have hz_red : reduceDomNeg hn_pos hn_odd z hz_norm = z := by
            have ⟨hrmem, ur, hur, hreq⟩ := reduceDomNeg_spec hn_pos hn_odd z hz_norm
            exact ZSqrt3.eq_of_assoc_inDomNeg hz_dom (mem_domNeg.mp hrmem).2 hur hreq
          rw [← hz_red, reduceDomNeg_eq_iff]
          refine ⟨u, hu, ?_⟩
          dsimp only [α, w₀]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hw₀_eq, hw]; ring
        · set w' := w.conj
          have hw' : z = π₀.conj * w' := by
            have := congrArg ZSqrt3.conj hw
            simpa [w', ZSqrt3.conj_conj, ZSqrt3.conj_mul] using this
          have hw'_norm : w'.norm = -(m : ℤ) := by
            have h1 := congrArg ZSqrt3.norm hw'
            rw [ZSqrt3.norm_mul, ZSqrt3.norm_conj, hz_norm, hπ₀_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast
            exact mul_left_cancel₀ hp0 (by linarith)
          set w₀ := reduceDomNeg hm_pos hm_odd w' hw'_norm
          have ⟨hw₀_mem, u, hu, hw₀_eq⟩ := reduceDomNeg_spec hm_pos hm_odd w' hw'_norm
          refine ⟨(true, w₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw₀_mem⟩, ?_⟩
          have hz_red : reduceDomNeg hn_pos hn_odd z hz_norm = z := by
            have ⟨hrmem, ur, hur, hreq⟩ := reduceDomNeg_spec hn_pos hn_odd z hz_norm
            exact ZSqrt3.eq_of_assoc_inDomNeg hz_dom (mem_domNeg.mp hrmem).2 hur hreq
          rw [← hz_red, reduceDomNeg_eq_iff]
          refine ⟨u, hu, ?_⟩
          dsimp only [α, w₀]
          simp only [↓reduceIte]
          rw [hw₀_eq, hw']; ring
    rw [Finset.card_product] at hbij
    simp only [Finset.card_univ, Fintype.card_bool] at hbij
    have h2 := domNeg_card_eq_two_mul_atkin hn3
    have heq_card : (atkinSolutions3m n).card = (domNeg m).card := by omega
    rw [heq_card]
    exact domNeg_card_even hm3
  · -- Case 2: `p % 12 = 5`: `3` is a nonsquare mod `p`, so `atkinSolutions3m n = ∅` (card 0).
    have hnsq : ¬IsSquare (3 : ZMod p) := by
      rw [ZSqrt3.isSquare_three_iff_mod_twelve hp hp5]; omega
    have hempty : atkinSolutions3m n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      rw [mem_atkinSolutions3m] at hxy
      have : Fact p.Prime := ⟨hp⟩
      have h0 : (3 : ZMod p) * (x : ZMod p) ^ 2 = (y : ZMod p) ^ 2 := by
        have := congrArg (Nat.cast : ℕ → ZMod p) hxy.2.2.2
        have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
        push_cast at this; rw [hn0, zero_add] at this; exact this
      by_cases hx0 : (x : ZMod p) = 0
      · have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
        rw [hx0] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero] at h0
        have hy0 : (y : ZMod p) = 0 := mul_self_eq_zero.mp (by rw [← sq]; exact h0.symm)
        have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0
        rcases hpx with ⟨a, ha⟩
        rcases hpy with ⟨b, hb⟩
        have hp2_dvd : p * p ∣ n := by
          have : 3 * (p * a) ^ 2 = n + (p * b) ^ 2 := by rw [← ha, ← hb]; exact hxy.2.2.2
          have hsub : n = p * p * (3 * a ^ 2 - b ^ 2) := by
            have hle : b ^ 2 ≤ 3 * a ^ 2 := by
              have : p * p * b ^ 2 ≤ p * p * (3 * a ^ 2) := by nlinarith only [this]
              exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hp.pos hp.pos)
            zify [hle]
            have hthis : (3 * (p * a) ^ 2 : ℤ) = (n : ℤ) + ((p * b) ^ 2 : ℤ) := by exact_mod_cast this
            linarith
          exact ⟨3 * a ^ 2 - b ^ 2, hsub⟩
        exact hp.not_isUnit (hsq p hp2_dvd)
      · apply hnsq
        refine ⟨(y : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
        have hinv : (x : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        calc
          (3 : ZMod p) = 3 * ((x : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2) := by rw [hinv, mul_one]
          _ = (3 * (x : ZMod p) ^ 2) * ((x : ZMod p)⁻¹) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2 := by rw [h0]
          _ = ((y : ZMod p) * (x : ZMod p)⁻¹) * ((y : ZMod p) * (x : ZMod p)⁻¹) := by ring
    rw [hempty]; exact Even.zero
  · -- Case 3: `p % 12 = 7`: `3` is a nonsquare mod `p`, so `atkinSolutions3m n = ∅` (card 0).
    have hnsq : ¬IsSquare (3 : ZMod p) := by
      rw [ZSqrt3.isSquare_three_iff_mod_twelve hp hp5]; omega
    have hempty : atkinSolutions3m n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      rw [mem_atkinSolutions3m] at hxy
      have : Fact p.Prime := ⟨hp⟩
      have h0 : (3 : ZMod p) * (x : ZMod p) ^ 2 = (y : ZMod p) ^ 2 := by
        have := congrArg (Nat.cast : ℕ → ZMod p) hxy.2.2.2
        have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
        push_cast at this; rw [hn0, zero_add] at this; exact this
      by_cases hx0 : (x : ZMod p) = 0
      · have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0
        rw [hx0] at h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero] at h0
        have hy0 : (y : ZMod p) = 0 := mul_self_eq_zero.mp (by rw [← sq]; exact h0.symm)
        have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0
        rcases hpx with ⟨a, ha⟩
        rcases hpy with ⟨b, hb⟩
        have hp2_dvd : p * p ∣ n := by
          have : 3 * (p * a) ^ 2 = n + (p * b) ^ 2 := by rw [← ha, ← hb]; exact hxy.2.2.2
          have hsub : n = p * p * (3 * a ^ 2 - b ^ 2) := by
            have hle : b ^ 2 ≤ 3 * a ^ 2 := by
              have : p * p * b ^ 2 ≤ p * p * (3 * a ^ 2) := by nlinarith only [this]
              exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hp.pos hp.pos)
            zify [hle]
            have hthis : (3 * (p * a) ^ 2 : ℤ) = (n : ℤ) + ((p * b) ^ 2 : ℤ) := by exact_mod_cast this
            linarith
          exact ⟨3 * a ^ 2 - b ^ 2, hsub⟩
        exact hp.not_isUnit (hsq p hp2_dvd)
      · apply hnsq
        refine ⟨(y : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
        have hinv : (x : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
        calc
          (3 : ZMod p) = 3 * ((x : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2) := by rw [hinv, mul_one]
          _ = (3 * (x : ZMod p) ^ 2) * ((x : ZMod p)⁻¹) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 * ((x : ZMod p)⁻¹) ^ 2 := by rw [h0]
          _ = ((y : ZMod p) * (x : ZMod p)⁻¹) * ((y : ZMod p) * (x : ZMod p)⁻¹) := by ring
    rw [hempty]; exact Even.zero
  · -- Case 4: `p % 12 = 11`, so `p` splits with `π₀.norm = -p` and `m % 12 = 1`.
    obtain ⟨π₀, hπ₀_abs⟩ := ZSqrt3.exists_norm_abs_eq_prime hp (Or.inr hp11)
    have hπ₀_norm : π₀.norm = -(p : ℤ) :=
      ZSqrt3.norm_eq_neg_of_mod_twelve_eq_eleven hp11 hπ₀_abs
    have hπ₀_prime : Prime π₀ := ZSqrt3.prime_of_norm_abs_prime hp hπ₀_abs
    have hπ₀_ne : π₀ ≠ 0 := hπ₀_prime.ne_zero
    have hπ₀c_ne : π₀.conj ≠ 0 := fun h => hπ₀_ne (by rw [← ZSqrt3.conj_conj π₀, h]; rfl)
    have hnot_dvd : ¬(π₀ ∣ π₀.conj) := ZSqrt3.not_dvd_conj_of_norm_abs_prime hp hp5 hπ₀_abs
    let α : Bool → ZSqrt3 := fun b => if b then π₀.conj else π₀
    have hα_norm : ∀ b, (α b).norm = -(p : ℤ) := by
      intro b; cases b <;> simp [α, ZSqrt3.norm_conj, hπ₀_norm]
    have hprod_norm : ∀ (b : Bool) (w : ZSqrt3), w ∈ domPos m →
        (α b * w).norm = -(n : ℤ) := by
      intro b w hw
      rw [ZSqrt3.norm_mul, hα_norm, (mem_domPos.mp hw).1]
      have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
      push_cast at hcast; linarith
    have hbij : ((Finset.univ : Finset Bool) ×ˢ domPos m).card = (domNeg n).card := by
      refine Finset.card_bij
        (fun a ha => reduceDomNeg hn_pos hn_odd (α a.1 * a.2)
          (hprod_norm a.1 a.2 (Finset.mem_product.mp ha).2)) ?_ ?_ ?_
      · intro a ha
        exact (reduceDomNeg_spec hn_pos hn_odd _ _).1
      · rintro ⟨b₁, w₁⟩ ha₁ ⟨b₂, w₂⟩ ha₂ heq
        have hw₁ := (Finset.mem_product.mp ha₁).2
        have hw₂ := (Finset.mem_product.mp ha₂).2
        rw [reduceDomNeg_eq_iff] at heq
        rcases heq with ⟨u, hu, hmul_eq⟩
        by_cases hb : b₁ = b₂
        · subst hb
          have hα_ne : α b₁ ≠ 0 := by cases b₁ <;> [exact hπ₀_ne; exact hπ₀c_ne]
          have hw_eq : w₁ = u * w₂ :=
            mul_left_cancel₀ hα_ne (by rw [hmul_eq]; ring)
          have hw12 := ZSqrt3.eq_of_assoc_inDomPos (mem_domPos.mp hw₂).2 (mem_domPos.mp hw₁).2 hu hw_eq
          exact Prod.ext rfl hw12
        · exfalso
          cases b₁ <;> cases b₂
          · exact hb rfl
          · simp only [α, Bool.false_eq_true, ↓reduceIte] at hmul_eq
            have hdvd : π₀ ∣ π₀.conj * w₂ := ⟨u.conj * w₁, by
              have hinv : u.conj * u = 1 := by rw [mul_comm, ZSqrt3.mul_conj, hu]; rfl
              calc
                π₀.conj * w₂ = 1 * (π₀.conj * w₂) := (one_mul _).symm
                _ = (u.conj * u) * (π₀.conj * w₂) := by rw [hinv]
                _ = u.conj * (u * (π₀.conj * w₂)) := by ring
                _ = u.conj * (π₀ * w₁) := by rw [← hmul_eq]
                _ = π₀ * (u.conj * w₁) := by ring⟩
            rcases hπ₀_prime.dvd_or_dvd hdvd with h1 | ⟨c, hc⟩
            · exact hnot_dvd h1
            · have hpm_dvd : p ∣ m := by
                have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hc
                rw [ZSqrt3.norm_mul, Int.natAbs_mul, hπ₀_abs, (mem_domPos.mp hw₂).1,
                  Int.natAbs_natCast] at h
                exact ⟨c.norm.natAbs, h⟩
              exact hp.not_dvd_one (hpcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)
          · simp only [α, Bool.false_eq_true, ↓reduceIte] at hmul_eq
            have hdvd : π₀ ∣ π₀.conj * w₁ := ⟨u * w₂, by rw [hmul_eq]; ring⟩
            rcases hπ₀_prime.dvd_or_dvd hdvd with h1 | ⟨c, hc⟩
            · exact hnot_dvd h1
            · have hpm_dvd : p ∣ m := by
                have h := congrArg (fun a : ZSqrt3 => a.norm.natAbs) hc
                rw [ZSqrt3.norm_mul, Int.natAbs_mul, hπ₀_abs, (mem_domPos.mp hw₁).1,
                  Int.natAbs_natCast] at h
                exact ⟨c.norm.natAbs, h⟩
              exact hp.not_dvd_one (hpcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm_dvd)
          · exact hb rfl
      · intro z hz
        have hz_norm : z.norm = -(n : ℤ) := (mem_domNeg.mp hz).1
        have hz_dom : ZSqrt3.InDomNeg z := (mem_domNeg.mp hz).2
        have hdvd_prod : π₀ ∣ z * z.conj := by
          refine ⟨π₀.conj * (m : ZSqrt3), ?_⟩
          rw [ZSqrt3.mul_conj, hz_norm, ← mul_assoc, ZSqrt3.mul_conj, hπ₀_norm]
          ext
          · simp only [ZSqrt3.mul_y, ZSqrt3.intCast_y, ZSqrt3.intCast_x, ZSqrt3.natCast_y,
              ZSqrt3.natCast_x, mul_zero, add_zero]
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast; linarith
          · simp
        rcases hπ₀_prime.dvd_or_dvd hdvd_prod with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hw_norm : w.norm = (m : ℤ) := by
            have h1 := congrArg ZSqrt3.norm hw
            rw [ZSqrt3.norm_mul, hz_norm, hπ₀_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast
            exact mul_left_cancel₀ hp0 (by linarith)
          set w₀ := reduceDomPos hm_pos hm_odd w hw_norm
          have ⟨hw₀_mem, u, hu, hw₀_eq⟩ := reduceDomPos_spec hm_pos hm_odd w hw_norm
          refine ⟨(false, w₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw₀_mem⟩, ?_⟩
          have hz_red : reduceDomNeg hn_pos hn_odd z hz_norm = z := by
            have ⟨hrmem, ur, hur, hreq⟩ := reduceDomNeg_spec hn_pos hn_odd z hz_norm
            exact ZSqrt3.eq_of_assoc_inDomNeg hz_dom (mem_domNeg.mp hrmem).2 hur hreq
          rw [← hz_red, reduceDomNeg_eq_iff]
          refine ⟨u, hu, ?_⟩
          dsimp only [α, w₀]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hw₀_eq, hw]; ring
        · set w' := w.conj
          have hw' : z = π₀.conj * w' := by
            have := congrArg ZSqrt3.conj hw
            simpa [w', ZSqrt3.conj_conj, ZSqrt3.conj_mul] using this
          have hw'_norm : w'.norm = (m : ℤ) := by
            have h1 := congrArg ZSqrt3.norm hw'
            rw [ZSqrt3.norm_mul, ZSqrt3.norm_conj, hz_norm, hπ₀_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hcast : ((p * m : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hpm
            push_cast at hcast
            exact mul_left_cancel₀ hp0 (by linarith)
          set w₀ := reduceDomPos hm_pos hm_odd w' hw'_norm
          have ⟨hw₀_mem, u, hu, hw₀_eq⟩ := reduceDomPos_spec hm_pos hm_odd w' hw'_norm
          refine ⟨(true, w₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw₀_mem⟩, ?_⟩
          have hz_red : reduceDomNeg hn_pos hn_odd z hz_norm = z := by
            have ⟨hrmem, ur, hur, hreq⟩ := reduceDomNeg_spec hn_pos hn_odd z hz_norm
            exact ZSqrt3.eq_of_assoc_inDomNeg hz_dom (mem_domNeg.mp hrmem).2 hur hreq
          rw [← hz_red, reduceDomNeg_eq_iff]
          refine ⟨u, hu, ?_⟩
          dsimp only [α, w₀]
          simp only [↓reduceIte]
          rw [hw₀_eq, hw']; ring
    rw [Finset.card_product] at hbij
    simp only [Finset.card_univ, Fintype.card_bool] at hbij
    have h2 := domNeg_card_eq_two_mul_atkin hn3
    have heq_card : (atkinSolutions3m n).card = (domPos m).card := by omega
    rw [heq_card]
    exact domPos_card_even hm2 hsq_m

/-- **Sieve of Atkin (2003) — Theorem 6.3**:
for any squarefree `n ≥ 2` with `n % 12 = 11`, `n` is prime **if and only if** the number
of integer pairs `(x, y)` with `x > y > 0` satisfying `3 * x^2 - y^2 = n` is **odd**. -/
theorem atkin_3x2_sub_y2_iff {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n) (hmod : n % 12 = 11) :
    n.Prime ↔ Odd (atkinSolutions3m n).card := by
  constructor
  · intro hp
    rw [atkin_3x2_sub_y2_prime hp hmod]
    exact odd_one
  · intro hodd
    by_contra hcomp
    have heven := atkin_3x2_sub_y2_composite hn2 hsq hmod hcomp
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- **Wheel-60 Specialization of Theorem 6.3**: on the four Wheel-60 strands
`r ∈ {11, 23, 47, 59}` (all `≡ 11 mod 12`), a squarefree stone `N = r + 60 * j ≥ 2` is prime
if and only if `3 * x^2 - y^2 = N` has an **odd** number of solutions with `x > y > 0`. -/
theorem atkin_wheel60_form3_iff {r j : ℕ}
    (hr : r ∈ ({11, 23, 47, 59} : Finset ℕ))
    (hN2 : 2 ≤ r + 60 * j)
    (hsq : Squarefree (r + 60 * j)) :
    (r + 60 * j).Prime ↔ Odd (atkinSolutions3m (r + 60 * j)).card := by
  have hmod : (r + 60 * j) % 12 = 11 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  exact atkin_3x2_sub_y2_iff hN2 hsq hmod

/-! ## Concrete verified checks -/

/-- Primes `11 = 3·2² - 1²` and `23 = 3·3² - 2²` each have exact solution count `1` (odd). -/
example : (atkinSolutions3m 11).card = 1 ∧ (atkinSolutions3m 23).card = 1 :=
  ⟨atkin_3x2_sub_y2_prime (by norm_num) (by decide),
   atkin_3x2_sub_y2_prime (by norm_num) (by decide)⟩

/-- Squarefree composites `35 = 5·7` (0 solutions) and `143 = 11·13` (2 solutions) are even. -/
example : Even (atkinSolutions3m 35).card ∧ Even (atkinSolutions3m 143).card := by
  have hsq35 : Squarefree 35 := by
    change Squarefree (5 * 7)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  have hsq143 : Squarefree 143 := by
    change Squarefree (11 * 13)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  exact ⟨atkin_3x2_sub_y2_composite (by decide) hsq35 (by decide) (by norm_num),
         atkin_3x2_sub_y2_composite (by decide) hsq143 (by decide) (by norm_num)⟩

end Primorial
