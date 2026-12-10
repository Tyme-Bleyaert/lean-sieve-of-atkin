/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Sieve of Atkin — Theorem 6.2 (`3x² + y² = n`)

This module proves Atkin & Bernstein's Theorem 6.2 (2003) from scratch:
for any odd squarefree `n ≥ 2` with `n % 3 = 1` (in particular, all squarefree stones on the
four Wheel-60 Atkin strands `r ∈ {7, 19, 31, 43}` with `n % 12 = 7`),
`n` is prime **if and only if** the number of positive integer solutions `(x, y)` to
`3 * x^2 + y^2 = n` is **odd**.

## Structure
1. Self-contained Eisenstein integers `EisensteinInt` (`ℤ[ω]`, `ω² + ω + 1 = 0`) with
   `CommRing`, conjugation `conj`, multiplicative `norm`, and `EuclideanDomain` via exact
   rational rounding (`|e_u² - e_u e_v + e_v²| ≤ 3/4 < 1`).
2. Elementary characterization of `-3` being a square mod `p` for primes `p ≥ 5`.
3. `atkin_3x2_add_y2_prime`: for prime `p % 3 = 1`, `(atkinSolutions3 p).card = 1`.
4. `atkin_3x2_add_y2_composite`: for odd squarefree composite `n ≥ 2` with `n % 3 = 1`,
   `Even (atkinSolutions3 n).card` (via the exact bijection `H₃(p * m) ≃ Bool × H₃(m)`).
5. `atkin_3x2_add_y2_iff` and `atkin_wheel60_form2_iff`.
-/

namespace Primorial

/-! ## Part 1: Self-contained Eisenstein integers `ℤ[ω]` as a `EuclideanDomain` -/

/-- An Eisenstein integer `u + v * ω` where `ω² + ω + 1 = 0`. -/
@[ext]
structure EisensteinInt where
  u : ℤ
  v : ℤ
  deriving DecidableEq

namespace EisensteinInt

def zero : EisensteinInt := ⟨0, 0⟩
def one : EisensteinInt := ⟨1, 0⟩
def add (a b : EisensteinInt) : EisensteinInt := ⟨a.u + b.u, a.v + b.v⟩
def neg (a : EisensteinInt) : EisensteinInt := ⟨-a.u, -a.v⟩
def mul (a b : EisensteinInt) : EisensteinInt :=
  ⟨a.u * b.u - a.v * b.v, a.u * b.v + a.v * b.u - a.v * b.v⟩

/-- Complex conjugation in `ℤ[ω]`: since `conj ω = -1 - ω`, `conj (u + vω) = (u - v) - vω`. -/
def conj (a : EisensteinInt) : EisensteinInt := ⟨a.u - a.v, -a.v⟩

/-- Norm `N(u + vω) = u² - uv + v² ≥ 0`. -/
def norm (a : EisensteinInt) : ℤ := a.u * a.u - a.u * a.v + a.v * a.v

instance : Zero EisensteinInt := ⟨zero⟩
instance : One EisensteinInt := ⟨one⟩
instance : Add EisensteinInt := ⟨add⟩
instance : Neg EisensteinInt := ⟨neg⟩
instance : Mul EisensteinInt := ⟨mul⟩

@[simp] lemma zero_u : (0 : EisensteinInt).u = 0 := rfl
@[simp] lemma zero_v : (0 : EisensteinInt).v = 0 := rfl
@[simp] lemma one_u : (1 : EisensteinInt).u = 1 := rfl
@[simp] lemma one_v : (1 : EisensteinInt).v = 0 := rfl
@[simp] lemma add_u (a b : EisensteinInt) : (a + b).u = a.u + b.u := rfl
@[simp] lemma add_v (a b : EisensteinInt) : (a + b).v = a.v + b.v := rfl
@[simp] lemma neg_u (a : EisensteinInt) : (-a).u = -a.u := rfl
@[simp] lemma neg_v (a : EisensteinInt) : (-a).v = -a.v := rfl
@[simp] lemma mul_u (a b : EisensteinInt) : (a * b).u = a.u * b.u - a.v * b.v := rfl
@[simp] lemma mul_v (a b : EisensteinInt) : (a * b).v = a.u * b.v + a.v * b.u - a.v * b.v := rfl
@[simp] lemma conj_u (a : EisensteinInt) : (conj a).u = a.u - a.v := rfl
@[simp] lemma conj_v (a : EisensteinInt) : (conj a).v = -a.v := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := (-·)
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
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    show (⟨Int.negSucc n, 0⟩ : EisensteinInt) = -(⟨(n + 1 : ℕ), 0⟩ : EisensteinInt)
    ext
    · simp [Int.negSucc_eq]
    · simp

@[simp] lemma sub_u (a b : EisensteinInt) : (a - b).u = a.u - b.u := by
  change (a + -b).u = _; simp [sub_eq_add_neg]
@[simp] lemma sub_v (a b : EisensteinInt) : (a - b).v = a.v - b.v := by
  change (a + -b).v = _; simp [sub_eq_add_neg]
@[simp] lemma natCast_u (n : ℕ) : (n : EisensteinInt).u = n := rfl
@[simp] lemma natCast_v (n : ℕ) : (n : EisensteinInt).v = 0 := rfl
@[simp] lemma intCast_u (n : ℤ) : (n : EisensteinInt).u = n := rfl
@[simp] lemma intCast_v (n : ℤ) : (n : EisensteinInt).v = 0 := rfl

lemma conj_zero : conj 0 = 0 := rfl
lemma conj_conj (a : EisensteinInt) : conj (conj a) = a := by ext <;> simp
lemma conj_mul (a b : EisensteinInt) : conj (a * b) = conj a * conj b := by ext <;> simp <;> ring
lemma norm_zero : norm 0 = 0 := rfl
lemma norm_one : norm 1 = 1 := rfl
lemma norm_neg (a : EisensteinInt) : norm (-a) = norm a := by simp [norm]
lemma norm_conj (a : EisensteinInt) : norm (conj a) = norm a := by simp [norm]; ring
lemma norm_mul (a b : EisensteinInt) : norm (a * b) = norm a * norm b := by simp [norm]; ring
lemma mul_conj (a : EisensteinInt) : a * conj a = (norm a : EisensteinInt) := by
  ext <;> simp [norm] <;> ring

lemma norm_nonneg (a : EisensteinInt) : 0 ≤ norm a := by
  have h : 4 * norm a = (2 * a.u - a.v) ^ 2 + 3 * a.v ^ 2 := by simp [norm]; ring
  nlinarith only [h]

lemma norm_eq_zero_iff (a : EisensteinInt) : norm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h4 : (2 * a.u - a.v) ^ 2 + 3 * a.v ^ 2 = 0 := by
      have : 4 * norm a = (2 * a.u - a.v) ^ 2 + 3 * a.v ^ 2 := by simp [norm]; ring
      linarith
    have hv : a.v = 0 := by nlinarith only [h4]
    have hu : a.u = 0 := by nlinarith only [h4, hv]
    ext <;> assumption
  · rintro rfl; rfl

lemma norm_pos_iff (a : EisensteinInt) : 0 < norm a ↔ a ≠ 0 := by
  have hnn := norm_nonneg a
  constructor
  · intro h h0; rw [h0, norm_zero] at h; omega
  · intro hne
    have hne0 : norm a ≠ 0 := fun h0 => hne ((norm_eq_zero_iff a).mp h0)
    omega

instance : Nontrivial EisensteinInt :=
  ⟨⟨0, 1, fun h => by have := congrArg EisensteinInt.u h; simp at this⟩⟩

instance : NoZeroDivisors EisensteinInt :=
  ⟨fun {a b} hab => by
    have h := congrArg norm hab
    rw [norm_mul, norm_zero] at h
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)⟩

instance : IsDomain EisensteinInt :=
  NoZeroDivisors.to_isDomain _

lemma isUnit_iff_norm_eq_one (a : EisensteinInt) : IsUnit a ↔ norm a = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : norm u.val * norm u.inv = 1 := by rw [← norm_mul, u.val_inv, norm_one]
    have ha := norm_nonneg u.val
    have hb := norm_nonneg u.inv
    have hb1 : 1 ≤ norm u.inv := by nlinarith only [h, ha, hb]
    nlinarith only [h, ha, hb1]
  · intro h
    exact isUnit_iff_exists_inv.mpr ⟨conj a, by rw [mul_conj, h]; rfl⟩

/-- Pure-integer nearest-multiple quotient `(2 * x + d) / (2 * d)`, satisfying
`|2 * (x - q * d)| ≤ d` for all `d > 0`. -/
def intRoundDiv (x d : ℤ) : ℤ := (2 * x + d) / (2 * d)

private lemma two_mul_sub_intRoundDiv_le (x d : ℤ) (hd : 0 < d) :
    -d ≤ 2 * (x - intRoundDiv x d * d) ∧ 2 * (x - intRoundDiv x d * d) ≤ d := by
  have hdiv := Int.emod_add_mul_ediv (2 * x + d) (2 * d)
  have hrem0 : 0 ≤ (2 * x + d) % (2 * d) := Int.emod_nonneg _ (by omega)
  have hrem1 : (2 * x + d) % (2 * d) < 2 * d := Int.emod_lt_of_pos _ (by omega)
  dsimp only [intRoundDiv]
  constructor <;> linarith

/-- Euclidean quotient in `ℤ[ω]` via pure-integer nearest-multiple rounding. -/
def div (a b : EisensteinInt) : EisensteinInt :=
  if b = 0 then 0
  else
    let num := a * conj b
    let d := norm b
    ⟨intRoundDiv num.u d, intRoundDiv num.v d⟩

def mod (a b : EisensteinInt) : EisensteinInt := a - div a b * b

lemma norm_mod_lt (a : EisensteinInt) {b : EisensteinInt} (hb : b ≠ 0) :
    (mod a b).norm.natAbs < b.norm.natAbs := by
  have hd : 0 < norm b := (norm_pos_iff b).mpr hb
  set num := a * conj b
  set q := div a b
  have hq : q = ⟨intRoundDiv num.u (norm b), intRoundDiv num.v (norm b)⟩ := by
    simp [q, div, hb, num]
  set r := mod a b
  have hr_conj : r * conj b = num - (norm b : EisensteinInt) * q := by
    dsimp only [r, mod, num, q]
    rw [sub_mul, mul_assoc, mul_conj, mul_comm (div a b)]
  have hru : (r * conj b).u = num.u - intRoundDiv num.u (norm b) * norm b := by
    rw [hr_conj, hq]; simp; ring
  have hrv : (r * conj b).v = num.v - intRoundDiv num.v (norm b) * norm b := by
    rw [hr_conj, hq]; simp; ring
  have hbu := two_mul_sub_intRoundDiv_le num.u (norm b) hd
  have hbv := two_mul_sub_intRoundDiv_le num.v (norm b) hd
  set eu : ℤ := 2 * (r * conj b).u
  set ev : ℤ := 2 * (r * conj b).v
  have heu : -(norm b) ≤ eu ∧ eu ≤ norm b := by dsimp only [eu]; rw [hru]; exact hbu
  have hev : -(norm b) ≤ ev ∧ ev ≤ norm b := by dsimp only [ev]; rw [hrv]; exact hbv
  have h4norm : 4 * (r * conj b).norm = eu ^ 2 - eu * ev + ev ^ 2 := by
    simp only [eu, ev, norm]; ring
  have hbound : 4 * (r * conj b).norm ≤ 3 * (norm b) ^ 2 := by
    have h1 : eu ^ 2 ≤ (norm b) ^ 2 := by nlinarith only [heu]
    have h2 : ev ^ 2 ≤ (norm b) ^ 2 := by nlinarith only [hev]
    have h3 : -(eu * ev) ≤ (norm b) ^ 2 := by nlinarith only [heu, hev]
    linarith
  have hmul : (r * conj b).norm = r.norm * norm b := by rw [norm_mul, norm_conj]
  have hr_lt : r.norm < norm b := by
    rw [hmul] at hbound
    nlinarith only [hbound, hd]
  have hr_nn := norm_nonneg r
  omega

instance : EuclideanDomain EisensteinInt where
  quotient := div
  remainder := mod
  quotient_zero a := by simp [div]
  quotient_mul_add_remainder_eq a b := by simp [mod]; ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun a : EisensteinInt => a.norm.natAbs) wellFounded_lt
  remainder_lt a b hb := norm_mod_lt a hb
  mul_left_not_lt a b hb := by
    change ¬(a * b).norm.natAbs < a.norm.natAbs
    rw [norm_mul, Int.natAbs_mul]
    have hb1 : 1 ≤ b.norm.natAbs := by
      have := (norm_pos_iff b).mpr hb; omega
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ hb1)

lemma prime_of_norm_prime {π : EisensteinInt} {p : ℕ}
    (hp : p.Prime) (hnorm : π.norm = (p : ℤ)) : Prime π := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (isUnit_iff_norm_eq_one π).mp hu
    rw [hnorm] at h1
    exact hp.ne_one (by omega)
  · intro u v huv
    have hmul : u.norm.natAbs * v.norm.natAbs = p := by
      have h1 : (u.norm * v.norm).natAbs = p := by
        rw [← norm_mul, ← huv, hnorm]
        exact Int.natAbs_natCast p
      rwa [Int.natAbs_mul] at h1
    rcases (Nat.dvd_prime hp).mp ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
    · left
      rw [isUnit_iff_norm_eq_one]
      have := norm_nonneg u; omega
    · right
      rw [isUnit_iff_norm_eq_one]
      have hv1 : v.norm.natAbs = 1 := by
        rw [hup] at hmul
        exact Nat.mul_left_cancel hp.pos (by rw [hmul, mul_one])
      have := norm_nonneg v; omega

end EisensteinInt

/-! ## Part 2: Elementary characterization of `-3` as a square mod `p` -/

/-- For any prime `p ≡ 1 (mod 3)`, `-3` is a square modulo `p`. -/
lemma exists_sq_eq_neg_three_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    ∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  have hp4 : 4 ≤ p := by have := hp.two_le; omega
  set k := (p - 1) / 3
  have hk_mul : 3 * k = p - 1 := by omega
  have hk_pos : 0 < k := by omega
  set u : (ZMod p)ˣ := g ^ k
  have hu3 : (u : ZMod p) ^ 3 = 1 := by
    have : u ^ 3 = 1 := by
      rw [show u ^ 3 = g ^ (k * 3) from (pow_mul g k 3).symm, mul_comm, hk_mul, ← hord_g,
        pow_orderOf_eq_one]
    simpa using congrArg Units.val this
  have hu_ne1 : (u : ZMod p) ≠ 1 := by
    intro h1
    have hu1 : u = 1 := Units.ext h1
    have hle : orderOf g ≤ k := orderOf_le_of_pow_eq_one hk_pos hu1
    omega
  have hpoly : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
    linear_combination hu3
  have hquad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hu_ne1)
  set s : ZMod p := 2 * (u : ZMod p) + 1
  have hs2 : s ^ 2 + 3 = 0 := by
    dsimp only [s]; linear_combination 4 * hquad
  refine ⟨(s.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa using hs2

/-- Conversely, if `p ≥ 5` is prime and `-3` is a square mod `p`, then `p % 3 = 1`. -/
lemma prime_mod_three_eq_one_of_sq_eq_neg_three {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {s : ZMod p} (hs : s ^ 2 = -3) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  set g : ZMod p := (-1 + s) * (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2_ne
  have hquad : g ^ 2 + g + 1 = 0 := by
    have h4 : (2 : ZMod p) ^ 2 * (g ^ 2 + g + 1) = 0 := by
      dsimp only [g]
      have hmul : (2 : ZMod p) * ((-1 + s) * (2 : ZMod p)⁻¹) = -1 + s := by
        rw [mul_left_comm, h2inv, mul_one]
      have hsq : ((2 : ZMod p) * ((-1 + s) * (2 : ZMod p)⁻¹)) ^ 2 = (-1 + s) ^ 2 := by
        rw [hmul]
      linear_combination hsq + 2 * hmul + hs
    exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 h2_ne)
  have hg3 : g ^ 3 = 1 := by linear_combination (g - 1) * hquad
  have hg_ne0 : g ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide)] at hg3; exact zero_ne_one hg3
  have hg_ne1 : g ≠ 1 := by
    intro h1
    rw [h1] at hquad
    exact h3_ne (by linear_combination hquad)
  have hord_dvd3 : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
  have hord_ne1 : orderOf g ≠ 1 := by
    intro h1
    exact hg_ne1 (orderOf_eq_one_iff.mp h1)
  have hord3 : orderOf g = 3 := ((Nat.dvd_prime Nat.prime_three).mp hord_dvd3).resolve_left hord_ne1
  have hord_pm1 : orderOf g ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hg_ne0)
  rw [hord3] at hord_pm1
  rcases hord_pm1 with ⟨c, hc⟩
  omega

/-! ## Part 3: Atkin's Second Quadratic Form `3x² + y² = n` -/

/-- Positive integer solutions `(x, y)` to Atkin's second form `3 * x^2 + y^2 = n`. -/
def atkinSolutions3 (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (n / 2 + 1)) ×ˢ (Finset.Icc 1 n)).filter (fun p => 3 * p.1 ^ 2 + p.2 ^ 2 = n)

/-- Computable fast counter for positive solutions `(x, y)` to `3 * x^2 + y^2 = n`. -/
def atkinCount3 (n : ℕ) : ℕ :=
  let xmax := (n / 3).sqrt
  let ymax := n.sqrt
  ((List.range xmax).map (· + 1)).foldl (fun acc x =>
    let rem := n - 3 * x * x
    let y := rem.sqrt
    if 0 < y ∧ y ≤ ymax ∧ 3 * x * x + y * y = n then acc + 1 else acc) 0

private lemma mem_atkinSolutions3 {n x y : ℕ} :
    (x, y) ∈ atkinSolutions3 n ↔ 1 ≤ x ∧ 1 ≤ y ∧ 3 * x ^ 2 + y ^ 2 = n := by
  simp only [atkinSolutions3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, heq⟩; exact ⟨hx1, hy1, heq⟩
  · rintro ⟨hx1, hy1, heq⟩
    have hxle : x ≤ n / 2 + 1 := by
      have : 3 * x ^ 2 ≤ n := by omega
      have : x ≤ x ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) x
      omega
    have hyle : y ≤ n := by
      have : y ^ 2 ≤ n := by omega
      have : y ≤ y ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) y
      omega
    exact ⟨⟨⟨hx1, hxle⟩, ⟨hy1, hyle⟩⟩, heq⟩

private lemma foldl_count_if_3 {α : Type*} (p : α → Prop) [DecidablePred p]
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

/-- Exact bridge: `atkinCount3 n` equals `(atkinSolutions3 n).card` for every `n : ℕ`. -/
theorem atkinCount3_eq_card (n : ℕ) : atkinCount3 n = (atkinSolutions3 n).card := by
  unfold atkinCount3
  dsimp only
  let pred : ℕ → Prop := fun x =>
    0 < (n - 3 * x * x).sqrt ∧ (n - 3 * x * x).sqrt ≤ n.sqrt ∧
      3 * x * x + (n - 3 * x * x).sqrt * (n - 3 * x * x).sqrt = n
  have hfold := foldl_count_if_3 pred ((List.range (n / 3).sqrt).map (· + 1)) 0
  rw [hfold, zero_add]
  have hnodup_map : ((List.range (n / 3).sqrt).map (· + 1)).Nodup :=
    List.nodup_range.map (fun _ _ h => Nat.succ.inj h)
  have hnodup_filt : (((List.range (n / 3).sqrt).map (· + 1)).filter
      (fun x => decide (pred x))).Nodup := hnodup_map.filter _
  rw [← List.toFinset_card_of_nodup hnodup_filt]
  refine Finset.card_bij (fun x _ => (x, (n - 3 * x * x).sqrt)) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hx
    rcases hx with ⟨⟨k, _, rfl⟩, hy_pos, _, heq⟩
    rw [mem_atkinSolutions3]
    refine ⟨by omega, by omega, ?_⟩
    linarith [sq (k + 1), sq ((n - 3 * (k + 1) * (k + 1)).sqrt)]
  · intro x₁ _ x₂ _ heq
    exact (Prod.mk.inj heq).1
  · rintro ⟨x, y⟩ hxy
    rw [mem_atkinSolutions3] at hxy
    rcases hxy with ⟨hx1, hy1, heq⟩
    have h3x : 3 * x * x + y * y = n := by linarith [sq x, sq y]
    have hrem : n - 3 * x * x = y * y := by omega
    have hsqrt : (n - 3 * x * x).sqrt = y := by rw [hrem]; exact Nat.sqrt_eq y
    have hx_le : x ≤ (n / 3).sqrt := by
      rw [Nat.le_sqrt]
      have : 3 * (x * x) ≤ n := by
        have : 3 * x * x = 3 * (x * x) := by ring
        omega
      omega
    have hy_le : y ≤ n.sqrt := by rw [Nat.le_sqrt]; omega
    refine ⟨x, ?_, Prod.ext rfl hsqrt⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨x - 1, by omega, by omega⟩, by rw [hsqrt]; omega, by rw [hsqrt]; exact hy_le,
      by rw [hsqrt]; exact h3x⟩

/-- Any Eisenstein integer of odd norm has an associate (`±1`, `±ω`, `±ω²`) with even `v`. -/
private lemma exists_associate_even_v {z : EisensteinInt} (_hodd : z.norm % 2 = 1) :
    ∃ z' : EisensteinInt, z'.norm = z.norm ∧ Even z'.v := by
  set ω : EisensteinInt := ⟨0, 1⟩
  have hω_norm : ω.norm = 1 := by decide
  by_cases hv : Even z.v
  · exact ⟨z, rfl, hv⟩
  · by_cases hu : Even z.u
    · -- `u` even, `v` odd: multiply by `ω` → `(u + vω)ω = ⟨-v, u - v⟩`? Wait: check `mul_v`:
      -- `⟨u, v⟩ * ⟨0, 1⟩ = ⟨-v, u - v⟩` (odd `v`), multiply by `ω² = ⟨-1, -1⟩`:
      -- `⟨u, v⟩ * ⟨-1, -1⟩ = ⟨-u + v, -u⟩` has EVEN `v = -u`!
      set ω2 : EisensteinInt := ⟨-1, -1⟩
      have hω2_norm : ω2.norm = 1 := by decide
      refine ⟨z * ω2, by rw [EisensteinInt.norm_mul, hω2_norm, mul_one], ?_⟩
      rcases hu with ⟨t, ht⟩
      exact ⟨-t, by simp [ω2, ht]⟩
    · -- `u` odd, `v` odd: `z * ω = ⟨-v, u - v⟩` has EVEN `v = u - v`!
      refine ⟨z * ω, by rw [EisensteinInt.norm_mul, hω_norm, mul_one], ?_⟩
      have hu1 : z.u % 2 = 1 := by
        by_contra h; exact hu ⟨z.u / 2, by omega⟩
      have hv1 : z.v % 2 = 1 := by
        by_contra h; exact hv ⟨z.v / 2, by omega⟩
      exact ⟨(z.u - z.v) / 2, by simp [ω]; omega⟩

/-- **Existence & Uniqueness for Theorem 6.2**: for any prime `p` with `p % 3 = 1`, there is
**exactly one** positive integer solution `(x, y)` to `3 * x^2 + y^2 = p`. -/
theorem atkin_3x2_add_y2_prime {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    (atkinSolutions3 p).card = 1 := by
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    have hne4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  -- Step 1: Existence via `EisensteinInt` factorization.
  have hex : ∃ x y : ℕ, (x, y) ∈ atkinSolutions3 p := by
    obtain ⟨t, ht⟩ := exists_sq_eq_neg_three_of_prime_mod_three_eq_one hp hmod
    -- In `ℤ[ω]`, `p ∣ t² + 3 = (t + 1 + 2ω)(t - 1 - 2ω)`, yet `p` divides neither factor!
    set f₁ : EisensteinInt := ⟨t + 1, 2⟩
    set f₂ : EisensteinInt := ⟨t - 1, -2⟩
    have hf_prod : f₁ * f₂ = ((t ^ 2 + 3 : ℤ) : EisensteinInt) := by
      change f₁ * f₂ = ⟨t ^ 2 + 3, 0⟩
      ext <;> simp [f₁, f₂] <;> ring
    have hp_dvd_prod : (p : EisensteinInt) ∣ f₁ * f₂ := by
      rw [hf_prod]
      rcases ht with ⟨k, hk⟩
      exact ⟨(k : EisensteinInt), by rw [hk]; ext <;> simp⟩
    have hp_not_dvd_f1 : ¬(p : EisensteinInt) ∣ f₁ := by
      rintro ⟨q, hq⟩
      have hv := congrArg EisensteinInt.v hq
      simp [f₁] at hv
      have hdvd : (p : ℤ) ∣ 2 := ⟨q.v, hv⟩
      have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
      have := Nat.le_of_dvd (by decide) hnat; omega
    have hp_not_dvd_f2 : ¬(p : EisensteinInt) ∣ f₂ := by
      rintro ⟨q, hq⟩
      have hv := congrArg EisensteinInt.v hq
      simp [f₂] at hv
      have hdvd : (p : ℤ) ∣ 2 := ⟨-q.v, by linarith⟩
      have hnat : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
      have := Nat.le_of_dvd (by decide) hnat; omega
    have hp_not_prime : ¬Prime (p : EisensteinInt) := fun hpr =>
      (hpr.dvd_or_dvd hp_dvd_prod).elim hp_not_dvd_f1 hp_not_dvd_f2
    have hp_not_irr : ¬Irreducible (p : EisensteinInt) := by
      rwa [irreducible_iff_prime]
    have hp_not_unit : ¬IsUnit (p : EisensteinInt) := by
      rw [EisensteinInt.isUnit_iff_norm_eq_one]
      simp [EisensteinInt.norm]; nlinarith only [hp7]
    have hfac : ∃ α β : EisensteinInt, (p : EisensteinInt) = α * β ∧ ¬IsUnit α ∧ ¬IsUnit β := by
      simpa [irreducible_iff, hp_not_unit, not_forall, not_or] using hp_not_irr
    obtain ⟨α, β, hpαβ, hαu, hβu⟩ := hfac
    have hmul_norm : α.norm.natAbs * β.norm.natAbs = p * p := by
      have h1 : (α.norm * β.norm).natAbs = p * p := by
        rw [← EisensteinInt.norm_mul, ← hpαβ]
        simp [EisensteinInt.norm]
        exact Int.natAbs_natCast (p * p)
      rwa [Int.natAbs_mul] at h1
    have hα_ne1 : α.norm.natAbs ≠ 1 := by
      intro h1; apply hαu
      rw [EisensteinInt.isUnit_iff_norm_eq_one]
      have := EisensteinInt.norm_nonneg α; omega
    have hβ_ne1 : β.norm.natAbs ≠ 1 := by
      intro h1; apply hβu
      rw [EisensteinInt.isUnit_iff_norm_eq_one]
      have := EisensteinInt.norm_nonneg β; omega
    have hα_norm : α.norm = (p : ℤ) := by
      have hα_dvd : α.norm.natAbs ∣ p ^ 2 := by
        rw [sq]; exact ⟨β.norm.natAbs, hmul_norm.symm⟩
      have hα_eq : α.norm.natAbs = p := by
        rcases (Nat.dvd_prime_pow hp).mp hα_dvd with ⟨i, hi, heq⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp at heq; exact absurd heq hα_ne1
        · simpa using heq
        · exfalso
          simp only [pow_two] at heq
          rw [heq] at hmul_norm
          have hβ1 : β.norm.natAbs = 1 :=
            Nat.mul_left_cancel (Nat.mul_pos hp.pos hp.pos) (by rw [hmul_norm, mul_one])
          exact hβ_ne1 hβ1
      have := EisensteinInt.norm_nonneg α
      omega
    obtain ⟨z, hz_norm, ⟨x, hzv⟩⟩ :=
      exists_associate_even_v (z := α) (by rw [hα_norm]; exact_mod_cast hp_odd)
    set y : ℤ := z.u - x
    have heq_z : 3 * x ^ 2 + y ^ 2 = (p : ℤ) := by
      have hn : z.u * z.u - z.u * z.v + z.v * z.v = (p : ℤ) := by
        simpa [EisensteinInt.norm] using hz_norm.trans hα_norm
      rw [hzv] at hn
      dsimp only [y]; linarith
    have hx_ne0 : x ≠ 0 := by
      intro h0; rw [h0] at heq_z
      have hpsq : y.natAbs * y.natAbs = p := by
        have : ((y.natAbs * y.natAbs : ℕ) : ℤ) = (p : ℤ) := by
          push_cast; rw [← sq, sq_abs]; linarith
        exact Int.ofNat.inj this
      have hy2 : 2 ≤ y.natAbs := by
        by_contra hlt
        have : y.natAbs = 0 ∨ y.natAbs = 1 := by omega
        rcases this with h | h <;> rw [h] at hpsq <;> omega
      exact Nat.not_prime_mul (by omega) (by omega) (hpsq.symm ▸ hp)
    have hy_ne0 : y ≠ 0 := by
      intro h0; rw [h0] at heq_z
      have : (3 : ℤ) ∣ (p : ℤ) := ⟨x ^ 2, by linarith⟩
      omega
    refine ⟨x.natAbs, y.natAbs, mem_atkinSolutions3.mpr ⟨Int.natAbs_pos.mpr hx_ne0,
      Int.natAbs_pos.mpr hy_ne0, ?_⟩⟩
    have : ((3 * x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (p : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]; exact heq_z
    exact Int.ofNat.inj this
  -- Step 2: Uniqueness via elementary Brahmagupta identity for `3x² + y²`!
  have huniq : ∀ p₁ p₂ : ℕ × ℕ,
      p₁ ∈ atkinSolutions3 p → p₂ ∈ atkinSolutions3 p → p₁ = p₂ := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h1 h2
    rw [mem_atkinSolutions3] at h1 h2
    rcases h1 with ⟨hx1, hy1, heq1⟩
    rcases h2 with ⟨hx2, hy2, heq2⟩
    set a₁ : ℤ := (x₁ : ℤ)
    set b₁ : ℤ := (y₁ : ℤ)
    set a₂ : ℤ := (x₂ : ℤ)
    set b₂ : ℤ := (y₂ : ℤ)
    have hsq1 : 3 * a₁ ^ 2 + b₁ ^ 2 = (p : ℤ) := by
      have : ((3 * x₁ ^ 2 + y₁ ^ 2 : ℕ) : ℤ) = (p : ℤ) := congrArg Nat.cast heq1
      push_cast [a₁, b₁] at this ⊢; exact this
    have hsq2 : 3 * a₂ ^ 2 + b₂ ^ 2 = (p : ℤ) := by
      have : ((3 * x₂ ^ 2 + y₂ ^ 2 : ℕ) : ℤ) = (p : ℤ) := congrArg Nat.cast heq2
      push_cast [a₂, b₂] at this ⊢; exact this
    have hprod_dvd : (p : ℤ) ∣ (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by
      refine ⟨a₁ ^ 2 - a₂ ^ 2, ?_⟩
      have hdiff : (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) =
          a₁ ^ 2 * (3 * a₂ ^ 2 + b₂ ^ 2) - (3 * a₁ ^ 2 + b₁ ^ 2) * a₂ ^ 2 := by ring
      rw [hdiff, hsq1, hsq2]; ring
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hprod_dvd with hdiv1 | hdiv2
    · -- Case 1: `p ∣ a₁ * b₂ - b₁ * a₂` → forced to be `0`!
      have hbf : (b₁ * b₂ + 3 * a₁ * a₂) ^ 2 + 3 * (a₁ * b₂ - b₁ * a₂) ^ 2 = (p : ℤ) ^ 2 := by
        calc
          (b₁ * b₂ + 3 * a₁ * a₂) ^ 2 + 3 * (a₁ * b₂ - b₁ * a₂) ^ 2
              = (3 * a₁ ^ 2 + b₁ ^ 2) * (3 * a₂ ^ 2 + b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [hsq1, hsq2]; ring
      have hpos : 0 < b₁ * b₂ + 3 * a₁ * a₂ := by positivity
      rcases hdiv1 with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith only [h]
        have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by nlinarith only [hp_pos_z]
        have : 3 * (p : ℤ) ^ 2 ≤ 3 * ((p : ℤ) * k) ^ 2 := by
          have : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
          nlinarith only [this, hk2, hp2_pos]
        rw [← hk] at this
        nlinarith only [hbf, hpos, this, hp2_pos]
      have heq_cross : a₁ * b₂ = b₁ * a₂ := by rw [hk0, mul_zero] at hk; linarith
      have hsq_eq : a₁ ^ 2 * (p : ℤ) = a₂ ^ 2 * (p : ℤ) := by
        have : a₁ ^ 2 * (3 * a₂ ^ 2 + b₂ ^ 2) - (3 * a₁ ^ 2 + b₁ ^ 2) * a₂ ^ 2 =
            (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) := by ring
        rw [hsq1, hsq2, heq_cross] at this; linarith
      have ha_eq : a₁ ^ 2 = a₂ ^ 2 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hsq_eq
      have hx_eq : x₁ = x₂ := by
        have h1' : 0 ≤ a₁ := by positivity
        have h2' : 0 ≤ a₂ := by positivity
        have : a₁ = a₂ := by nlinarith only [ha_eq, h1', h2']
        omega
      subst hx_eq
      have hy_eq : y₁ = y₂ := by nlinarith only [heq1, heq2, hy1, hy2]
      subst hy_eq; rfl
    · -- Case 2: `p ∣ a₁ * b₂ + b₁ * a₂` → `3 * p^2 ≤ p^2`, impossible!
      exfalso
      have hbf : (b₁ * b₂ - 3 * a₁ * a₂) ^ 2 + 3 * (a₁ * b₂ + b₁ * a₂) ^ 2 = (p : ℤ) ^ 2 := by
        calc
          (b₁ * b₂ - 3 * a₁ * a₂) ^ 2 + 3 * (a₁ * b₂ + b₁ * a₂) ^ 2
              = (3 * a₁ ^ 2 + b₁ ^ 2) * (3 * a₂ ^ 2 + b₂ ^ 2) := by ring
          _ = (p : ℤ) ^ 2 := by rw [hsq1, hsq2]; ring
      have hpos : 0 < a₁ * b₂ + b₁ * a₂ := by positivity
      rcases hdiv2 with ⟨k, hk⟩
      have hp_pos_z : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have hk1 : 1 ≤ k := by nlinarith only [hk, hpos, hp_pos_z]
      have hk2 : 1 ≤ k ^ 2 := by nlinarith only [hk1]
      have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by nlinarith only [hp_pos_z]
      have h3p : 3 * (p : ℤ) ^ 2 ≤ 3 * ((p : ℤ) * k) ^ 2 := by
        have : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
        nlinarith only [this, hk2, hp2_pos]
      rw [← hk] at h3p
      nlinarith only [hbf, h3p, hp2_pos]
  obtain ⟨x, y, hxy⟩ := hex
  rw [Finset.card_eq_one]
  refine ⟨(x, y), ?_⟩
  ext q
  simp only [Finset.mem_singleton]
  exact ⟨fun hq => huniq q (x, y) hq hxy, fun hq => hq ▸ hxy⟩

/-! ## Part 4: Eisenstein Half-Plane Bijection for Squarefree Composites -/

/-- The finite set `H₃(k)` of Eisenstein integers `z = u + vω` with `norm z = k`,
`Even z.v`, and `0 < z.v`. -/
private def eisenHalfEven (k : ℕ) : Finset EisensteinInt :=
  ((Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))) ×ˢ (Finset.Icc (1 : ℤ) (2 * (k : ℤ))))
    |>.image (fun p => (⟨p.1, p.2⟩ : EisensteinInt))
    |>.filter (fun z => z.norm = (k : ℤ) ∧ Even z.v ∧ 0 < z.v)

private lemma mem_eisenHalfEven {k : ℕ} {z : EisensteinInt} :
    z ∈ eisenHalfEven k ↔ z.norm = (k : ℤ) ∧ Even z.v ∧ 0 < z.v := by
  simp only [eisenHalfEven, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc, Prod.exists, and_iff_right_iff_imp]
  rintro ⟨hnorm, _, hpos⟩
  have h4 : (2 * z.u - z.v) ^ 2 + 3 * z.v ^ 2 = 4 * (k : ℤ) := by
    have : 4 * z.norm = (2 * z.u - z.v) ^ 2 + 3 * z.v ^ 2 := by simp [EisensteinInt.norm]; ring
    linarith
  have hv_le : z.v ≤ 2 * (k : ℤ) := by nlinarith only [h4, hpos]
  have hu_bnd : -(2 * (k : ℤ)) ≤ z.u ∧ z.u ≤ 2 * (k : ℤ) := by
    have h2 : -(2 * (k : ℤ)) ≤ 2 * z.u - z.v ∧ 2 * z.u - z.v ≤ 2 * (k : ℤ) := by
      constructor <;> nlinarith only [h4, hpos]
    constructor <;> omega
  refine ⟨z.u, z.v, ⟨hu_bnd, ⟨by omega, hv_le⟩⟩, ?_⟩
  cases z; rfl

private lemma even_card_of_invol {α : Type*} [DecidableEq α]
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
          · intro hfx; exact hx2.1 (by rw [← hinvol x hx2.2, hfx, hinvol a ha])
          · intro hfx; exact hx1.1 (by rw [← hinvol x hx2.2, hfx])
        have heven' : Even s'.card := ih s'.card (by omega) s' hmem'
          (fun x hx => hinvol x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          (fun x hx => hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))) rfl
        rcases heven' with ⟨t, ht⟩
        exact ⟨t + 1, by omega⟩

private lemma eisenHalfEven_card_eq_two_mul_atkin {n : ℕ} (h3 : n % 3 ≠ 0) :
    (eisenHalfEven n).card = 2 * (atkinSolutions3 n).card := by
  have hcard :
      (eisenHalfEven n).card = ((Finset.univ : Finset Bool) ×ˢ atkinSolutions3 n).card := by
    symm
    refine Finset.card_bij
      (fun bp _ => (⟨(if bp.1 then (bp.2.2 : ℤ) else -(bp.2.2 : ℤ)) + (bp.2.1 : ℤ),
        2 * (bp.2.1 : ℤ)⟩ : EisensteinInt))
      ?_ ?_ ?_
    · rintro ⟨b, x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3] at h
      rw [mem_eisenHalfEven]
      refine ⟨?_, ⟨(x : ℤ), by dsimp only; ring⟩, by dsimp only; omega⟩
      simp only [EisensteinInt.norm]
      split_ifs <;> · rw [← h.2.2]; push_cast; ring
    · rintro ⟨b₁, x₁, y₁⟩ h₁ ⟨b₂, x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3] at h₁ h₂
      have hu := congrArg EisensteinInt.u heq
      have hv := congrArg EisensteinInt.v heq
      dsimp only at hu hv
      have hx : x₁ = x₂ := by omega
      subst hx
      cases b₁ <;> cases b₂ <;> simp at hu
      · have hy : y₁ = y₂ := by omega
        subst hy; rfl
      · omega
      · omega
      · have hy : y₁ = y₂ := by omega
        subst hy; rfl
    · intro z hz
      rw [mem_eisenHalfEven] at hz
      rcases hz with ⟨hnorm, ⟨x, hxv⟩, hpos⟩
      set y : ℤ := z.u - x
      have heq_z : 3 * x ^ 2 + y ^ 2 = (n : ℤ) := by
        have : z.u * z.u - z.u * z.v + z.v * z.v = (n : ℤ) := hnorm
        rw [hxv] at this; dsimp only [y]; linarith
      have hy_ne0 : y ≠ 0 := by
        intro h0; rw [h0] at heq_z
        have : (3 : ℤ) ∣ (n : ℤ) := ⟨x ^ 2, by linarith⟩
        omega
      have hx_pos : 1 ≤ x.natAbs := by omega
      have hy_pos : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy_ne0
      have heq_n : 3 * x.natAbs ^ 2 + y.natAbs ^ 2 = n := by
        have hcast : ((3 * x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]; exact heq_z
        exact Int.ofNat.inj hcast
      refine ⟨(decide (0 < y), x.natAbs, y.natAbs), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_atkinSolutions3]
        exact ⟨hx_pos, hy_pos, heq_n⟩
      · ext
        · dsimp only
          have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
          by_cases hyz : 0 < y
          · simp only [decide_eq_true_eq, hyz, ↓reduceIte]
            have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg (by omega)
            omega
          · simp only [decide_eq_true_eq, hyz, ↓reduceIte]
            have := Int.ofNat_natAbs_of_nonpos (by omega : y ≤ 0)
            omega
        · dsimp only
          have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
          omega
  rw [hcard, Finset.card_product]
  simp

private lemma eisenHalfEven_card_even_of_not_dvd_three {m : ℕ} (hm3 : m % 3 ≠ 0) :
    Even (eisenHalfEven m).card := by
  refine even_card_of_invol (eisenHalfEven m) (fun z => -EisensteinInt.conj z) ?_ ?_ ?_
  · intro z hz
    rw [mem_eisenHalfEven] at hz ⊢
    refine ⟨by rw [EisensteinInt.norm_neg, EisensteinInt.norm_conj]; exact hz.1, ?_, ?_⟩
    · simp [hz.2.1]
    · simp [hz.2.2]
  · intro z _
    ext <;> simp
  · intro z hz heq
    rw [mem_eisenHalfEven] at hz
    have hu := congrArg EisensteinInt.u heq
    simp at hu
    rcases hz.2.1 with ⟨x, hxv⟩
    have hzx : z.u = x := by omega
    have h3 : (m : ℤ) = 3 * x ^ 2 := by
      have : z.u * z.u - z.u * z.v + z.v * z.v = (m : ℤ) := hz.1
      rw [hzx, hxv] at this; linarith
    omega

/-- Normalize an Eisenstein integer to have positive `v`-coordinate. -/
private def posV (z : EisensteinInt) : EisensteinInt :=
  if 0 < z.v then z else -z

private lemma posV_norm (z : EisensteinInt) : (posV z).norm = z.norm := by
  unfold posV; split_ifs
  · rfl
  · exact EisensteinInt.norm_neg z

private lemma posV_even_v {z : EisensteinInt} (h : Even z.v) : Even (posV z).v := by
  unfold posV
  split_ifs
  · exact h
  · rcases h with ⟨t, ht⟩
    exact ⟨-t, by simp [ht]⟩

private lemma posV_pos_v {z : EisensteinInt} (hne : z.v ≠ 0) : 0 < (posV z).v := by
  unfold posV
  split_ifs with h
  · exact h
  · simp; omega

private lemma posV_eq_iff {z₁ z₂ : EisensteinInt} (h1 : z₁.v ≠ 0) (h2 : z₂.v ≠ 0) :
    posV z₁ = posV z₂ ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  by_cases ha : 0 < z₁.v <;> by_cases hb : 0 < z₂.v <;> simp only [posV, ha, hb, ↓reduceIte]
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

/-- **Atkin's Theorem 6.2 for Squarefree Composites**: for any odd squarefree composite
`n ≥ 2` with `n % 3 = 1`, the number of positive solutions `(x, y)` to `3 * x^2 + y^2 = n`
is **even**. -/
theorem atkin_3x2_add_y2_composite {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n)
    (hn_odd : n % 2 = 1) (hmod : n % 3 = 1) (hcomp : ¬n.Prime) :
    Even (atkinSolutions3 n).card := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  set m := n / p
  have hpm : p * m = n := Nat.mul_div_cancel' hpn
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hpm; omega
    have hm1 : m ≠ 1 := by
      intro h1; rw [h1, mul_one] at hpm; exact hcomp (hpm ▸ hp)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero hm0) hm1.symm
  have hpcop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    intro hpm_dvd
    have hp2 : p * p ∣ n := by
      rcases hpm_dvd with ⟨c, hc⟩
      exact ⟨c, by rw [← hpm, hc]; ring⟩
    exact hp.not_isUnit (hsq p hp2)
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hne2 : p ≠ 2 := by intro h2; rw [h2] at hpn; omega
    have hne3 : p ≠ 3 := by intro h3; rw [h3] at hpn; omega
    have hne4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro h3
    have hd : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h3).trans ⟨p, by linarith⟩
    omega
  by_cases hp2 : p % 3 = 2
  · -- Case 1: `p ≡ 2 (mod 3)` forces zero solutions to `3 * x^2 + y^2 = n`.
    have hempty : atkinSolutions3 n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      rw [mem_atkinSolutions3] at hxy
      have : Fact p.Prime := ⟨hp⟩
      have hpx : ¬p ∣ x := by
        intro hx
        have hpy2 : p ∣ y ^ 2 := by
          have h1 : p ∣ 3 * x ^ 2 + y ^ 2 := hxy.2.2.symm ▸ hpn
          have h2 : p ∣ 3 * x ^ 2 := dvd_mul_of_dvd_right (hx.trans (dvd_pow_self x (by decide))) 3
          exact (Nat.dvd_add_right h2).mp h1
        have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy2
        have hp2_n : p * p ∣ n := by
          rw [← hxy.2.2]
          rcases hx with ⟨cx, rfl⟩
          rcases hpy with ⟨cy, rfl⟩
          exact ⟨3 * cx ^ 2 + cy ^ 2, by ring⟩
        exact hp.not_isUnit (hsq p hp2_n)
      have hx_ne : (x : ZMod p) ≠ 0 := by
        intro h0; exact hpx ((ZMod.natCast_eq_zero_iff x p).mp h0)
      have hmod0 : ((3 * x ^ 2 + y ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (hxy.2.2.symm ▸ hpn)
      push_cast at hmod0
      set s : ZMod p := (y : ZMod p) * (x : ZMod p)⁻¹
      have hs2 : s ^ 2 = -3 := by
        have hinv : (x : ZMod p) * (x : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hx_ne
        dsimp only [s]
        have hx2 : ((x : ZMod p) * (x : ZMod p)⁻¹) ^ 2 = 1 := by rw [hinv, one_pow]
        linear_combination ((x : ZMod p)⁻¹) ^ 2 * hmod0 - 3 * hx2
      have := prime_mod_three_eq_one_of_sq_eq_neg_three hp hp5 hs2
      omega
    rw [hempty, Finset.card_empty]
    exact ⟨0, rfl⟩
  · -- Case 2: `p ≡ 1 (mod 3)`. Biject `eisenHalfEven n ≃ Bool × eisenHalfEven m`!
    have hp1 : p % 3 = 1 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y : ℕ, (x, y) ∈ atkinSolutions3 p := by
      have hc := atkin_3x2_add_y2_prime hp hp1
      have hpos : 0 < (atkinSolutions3 p).card := by rw [hc]; decide
      obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_pos.mp hpos
      exact ⟨x, y, hmem⟩
    rw [mem_atkinSolutions3] at hxy₀
    set u₀ : ℤ := (y₀ : ℤ) + (x₀ : ℤ)
    set v₀ : ℤ := 2 * (x₀ : ℤ)
    set π₀ : EisensteinInt := ⟨u₀, v₀⟩
    have hπ_norm : π₀.norm = (p : ℤ) := by
      simp only [π₀, EisensteinInt.norm, u₀, v₀]
      have : ((3 * x₀ ^ 2 + y₀ ^ 2 : ℕ) : ℤ) = (p : ℤ) := congrArg Nat.cast hxy₀.2.2
      push_cast at this; linarith
    have hπ_prime : Prime π₀ := EisensteinInt.prime_of_norm_prime hp hπ_norm
    have hπ_mul_conj : π₀ * EisensteinInt.conj π₀ = (p : EisensteinInt) := by
      rw [EisensteinInt.mul_conj, hπ_norm]; rfl
    have hu₀_odd : u₀ % 2 = 1 := by
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h2 | ho
        · omega
        · exact ho
      have hmod2 : (3 * x₀ ^ 2 + y₀ ^ 2) % 2 = 1 := by rw [hxy₀.2.2]; exact hp_odd
      have hx01 : x₀ % 2 = 0 ∨ x₀ % 2 = 1 := by omega
      have hy01 : y₀ % 2 = 0 ∨ y₀ % 2 = 1 := by omega
      rcases hx01 with hx | hx <;> rcases hy01 with hy | hy
      · exfalso
        obtain ⟨cx, rfl⟩ : ∃ c, x₀ = 2 * c := ⟨x₀ / 2, by omega⟩
        obtain ⟨cy, rfl⟩ : ∃ c, y₀ = 2 * c := ⟨y₀ / 2, by omega⟩
        have : 3 * (2 * cx) ^ 2 + (2 * cy) ^ 2 = 2 * (6 * cx ^ 2 + 2 * cy ^ 2) := by ring
        omega
      · dsimp only [u₀]; omega
      · dsimp only [u₀]; omega
      · exfalso
        obtain ⟨cx, rfl⟩ : ∃ c, x₀ = 2 * c + 1 := ⟨x₀ / 2, by omega⟩
        obtain ⟨cy, rfl⟩ : ∃ c, y₀ = 2 * c + 1 := ⟨y₀ / 2, by omega⟩
        have : 3 * (2 * cx + 1) ^ 2 + (2 * cy + 1) ^ 2 =
            2 * (6 * cx ^ 2 + 6 * cx + 2 * cy ^ 2 + 2 * cy + 2) := by ring
        omega
    have hπ_not_dvd_conj : ¬π₀ ∣ EisensteinInt.conj π₀ := by
      rintro ⟨q, hq⟩
      have hqn : q.norm = 1 := by
        have h1 : (EisensteinInt.conj π₀).norm = π₀.norm * q.norm := by
          rw [hq, EisensteinInt.norm_mul]
        rw [EisensteinInt.norm_conj, hπ_norm] at h1
        have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        exact mul_left_cancel₀ hp0 (by linarith)
      have hq4 : (2 * q.u - q.v) ^ 2 + 3 * q.v ^ 2 = 4 := by
        have : 4 * q.norm = (2 * q.u - q.v) ^ 2 + 3 * q.v ^ 2 := by simp [EisensteinInt.norm]; ring
        linarith
      have hqv_bnd : -1 ≤ q.v ∧ q.v ≤ 1 := by
        constructor <;> by_contra h <;> nlinarith only [hq4, h]
      have hqu_bnd : -2 ≤ q.u ∧ q.u ≤ 2 := by
        have h2 : -2 ≤ 2 * q.u - q.v ∧ 2 * q.u - q.v ≤ 2 := by
          constructor <;> by_contra h <;> nlinarith only [hq4, h]
        omega
      have hu_eq := congrArg EisensteinInt.u hq
      have hv_eq := congrArg EisensteinInt.v hq
      simp only [π₀, EisensteinInt.conj_u, EisensteinInt.conj_v, EisensteinInt.mul_u,
        EisensteinInt.mul_v, u₀, v₀] at hu_eq hv_eq
      have hqv_c : q.v = -1 ∨ q.v = 0 ∨ q.v = 1 := by omega
      have hqu_c : q.u = -2 ∨ q.u = -1 ∨ q.u = 0 ∨ q.u = 1 ∨ q.u = 2 := by omega
      rcases hqv_c with hv | hv | hv <;> rcases hqu_c with hu | hu | hu | hu | hu <;>
        rw [hv, hu] at hq4 hu_eq hv_eq <;> omega
    -- Parity preservation: multiplying by `π₀` or `conj π₀` preserves `Even v`!
    have hpar_mul : ∀ w : EisensteinInt, Even w.v →
        Even (π₀ * w).v ∧ Even (EisensteinInt.conj π₀ * w).v := by
      rintro w ⟨t, ht⟩
      constructor
      · refine ⟨u₀ * t + (x₀ : ℤ) * w.u - 2 * (x₀ : ℤ) * t, ?_⟩
        simp only [π₀, EisensteinInt.mul_v, v₀]; rw [ht]; ring
      · refine ⟨(u₀ - v₀) * t - (x₀ : ℤ) * w.u + 2 * (x₀ : ℤ) * t, ?_⟩
        simp only [π₀, EisensteinInt.conj_u, EisensteinInt.conj_v, EisensteinInt.mul_v, v₀]
        rw [ht]; ring
    have hv_ne_zero : ∀ z : EisensteinInt, z.norm = (n : ℤ) → z.v ≠ 0 := by
      intro z hzn hz0
      have hsqz : z.u * z.u = (n : ℤ) := by
        have : z.u * z.u - z.u * z.v + z.v * z.v = (n : ℤ) := hzn
        rw [hz0] at this; linarith
      have hnsq : z.u.natAbs * z.u.natAbs = n := by
        have : ((z.u.natAbs * z.u.natAbs : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [← sq, sq_abs, sq, hsqz]
        exact Int.ofNat.inj this
      have h1 : IsUnit z.u.natAbs := hsq z.u.natAbs ⟨1, by linarith⟩
      have : z.u.natAbs = 1 := Nat.isUnit_iff.mp h1
      nlinarith only [hnsq, this, hn2]
    have hv_ne_zero_m : ∀ w : EisensteinInt, w.norm = (m : ℤ) → w.v ≠ 0 := by
      intro w hwm hw0
      have hsqw : w.u * w.u = (m : ℤ) := by
        have : w.u * w.u - w.u * w.v + w.v * w.v = (m : ℤ) := hwm
        rw [hw0] at this; linarith
      have hmsq : w.u.natAbs * w.u.natAbs = m := by
        have : ((w.u.natAbs * w.u.natAbs : ℕ) : ℤ) = (m : ℤ) := by
          push_cast; rw [← sq, sq_abs, sq, hsqw]
        exact Int.ofNat.inj this
      have hsq_m : Squarefree m := by
        have hsq' : Squarefree (p * m) := by rwa [hpm]
        exact hsq'.of_mul_right
      have h1 : IsUnit w.u.natAbs := hsq_m w.u.natAbs ⟨1, by linarith⟩
      have : w.u.natAbs = 1 := Nat.isUnit_iff.mp h1
      nlinarith only [hmsq, this, hm2]
    -- Exact bijection `Bool × eisenHalfEven m ≃ eisenHalfEven n`!
    have hbij :
        (eisenHalfEven n).card = ((Finset.univ : Finset Bool) ×ˢ eisenHalfEven m).card := by
      symm
      refine Finset.card_bij
        (fun bw _ => posV ((if bw.1 then EisensteinInt.conj π₀ else π₀) * bw.2))
        ?_ ?_ ?_
      · rintro ⟨flag, w⟩ hw
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_eisenHalfEven] at hw
        rw [mem_eisenHalfEven]
        have hnorm : ((if flag then EisensteinInt.conj π₀ else π₀) * w).norm = (n : ℤ) := by
          rw [EisensteinInt.norm_mul, hw.1]
          split_ifs
          · rw [EisensteinInt.norm_conj, hπ_norm]; exact_mod_cast hpm
          · rw [hπ_norm]; exact_mod_cast hpm
        have heven : Even ((if flag then EisensteinInt.conj π₀ else π₀) * w).v := by
          split_ifs
          · exact (hpar_mul w hw.2.1).2
          · exact (hpar_mul w hw.2.1).1
        exact ⟨by rw [posV_norm]; exact hnorm, posV_even_v heven,
          posV_pos_v (hv_ne_zero _ hnorm)⟩
      · rintro ⟨f₁, w₁⟩ h₁ ⟨f₂, w₂⟩ h₂ heq
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_eisenHalfEven] at h₁ h₂
        have hnorm1 : ((if f₁ then EisensteinInt.conj π₀ else π₀) * w₁).norm = (n : ℤ) := by
          rw [EisensteinInt.norm_mul, h₁.1]
          split_ifs
          · rw [EisensteinInt.norm_conj, hπ_norm]; exact_mod_cast hpm
          · rw [hπ_norm]; exact_mod_cast hpm
        have hnorm2 : ((if f₂ then EisensteinInt.conj π₀ else π₀) * w₂).norm = (n : ℤ) := by
          rw [EisensteinInt.norm_mul, h₂.1]
          split_ifs
          · rw [EisensteinInt.norm_conj, hπ_norm]; exact_mod_cast hpm
          · rw [hπ_norm]; exact_mod_cast hpm
        have hpm_eq := (posV_eq_iff (hv_ne_zero _ hnorm1) (hv_ne_zero _ hnorm2)).mp heq
        have hπ_ne0 : π₀ ≠ 0 := by intro h0; rw [h0, EisensteinInt.norm_zero] at hπ_norm; omega
        have hπc_ne0 : EisensteinInt.conj π₀ ≠ 0 := by
          intro h0
          have hc := congrArg EisensteinInt.conj h0
          rw [EisensteinInt.conj_conj, EisensteinInt.conj_zero] at hc
          exact hπ_ne0 hc
        cases f₁ <;> cases f₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpm_eq
        · rcases hpm_eq with h | h
          · have hw := mul_left_cancel₀ hπ_ne0 h; subst hw; rfl
          · have hw : w₁ = -w₂ := mul_left_cancel₀ hπ_ne0 (by rw [h, mul_neg])
            have hv := congrArg EisensteinInt.v hw; simp at hv; omega
        · exfalso
          have hdvd : π₀ ∣ EisensteinInt.conj π₀ * w₂ := by
            rcases hpm_eq with h | h
            · exact ⟨w₁, h.symm⟩
            · exact ⟨-w₁, by rw [mul_neg, h, neg_neg]⟩
          rcases hπ_prime.dvd_or_dvd hdvd with hbad | hπw2
          · exact hπ_not_dvd_conj hbad
          · rcases hπw2 with ⟨q, hq⟩
            have hdiv_m : (p : ℤ) ∣ (m : ℤ) :=
              ⟨q.norm, by rw [← h₂.1, hq, EisensteinInt.norm_mul, hπ_norm]⟩
            exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hpcop dvd_rfl (Int.natCast_dvd_natCast.mp hdiv_m))
        · exfalso
          have hdvd : π₀ ∣ EisensteinInt.conj π₀ * w₁ := by
            rcases hpm_eq with h | h
            · exact ⟨w₂, h⟩
            · exact ⟨-w₂, by rw [mul_neg, h]⟩
          rcases hπ_prime.dvd_or_dvd hdvd with hbad | hπw1
          · exact hπ_not_dvd_conj hbad
          · rcases hπw1 with ⟨q, hq⟩
            have hdiv_m : (p : ℤ) ∣ (m : ℤ) :=
              ⟨q.norm, by rw [← h₁.1, hq, EisensteinInt.norm_mul, hπ_norm]⟩
            exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hpcop dvd_rfl (Int.natCast_dvd_natCast.mp hdiv_m))
        · rcases hpm_eq with h | h
          · have hw := mul_left_cancel₀ hπc_ne0 h; subst hw; rfl
          · have hw : w₁ = -w₂ := mul_left_cancel₀ hπc_ne0 (by rw [h, mul_neg])
            have hv := congrArg EisensteinInt.v hw; simp at hv; omega
      · -- Surjectivity
        intro z hz
        rw [mem_eisenHalfEven] at hz
        have hzzc : z * EisensteinInt.conj z = (n : EisensteinInt) := by
          rw [EisensteinInt.mul_conj, hz.1]; rfl
        have hπ_dvd_n : π₀ ∣ (n : EisensteinInt) := by
          have : (n : EisensteinInt) = (p : EisensteinInt) * (m : EisensteinInt) := by
            rw [← hpm]; push_cast; rfl
          rw [this, ← hπ_mul_conj]
          exact ⟨EisensteinInt.conj π₀ * (m : EisensteinInt), by ring⟩
        rw [← hzzc] at hπ_dvd_n
        rcases hπ_prime.dvd_or_dvd hπ_dvd_n with ⟨w, hw⟩ | ⟨w, hw⟩
        · have hwm : w.norm = (m : ℤ) := by
            have h1 : z.norm = π₀.norm * w.norm := by rw [hw, EisensteinInt.norm_mul]
            rw [hz.1, hπ_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            exact mul_left_cancel₀ hp0 (by rw [← h1]; exact_mod_cast hpm.symm)
          have hwe : Even w.v := by
            have hv := congrArg EisensteinInt.v hw
            simp only [π₀, EisensteinInt.mul_v, v₀] at hv
            rcases hz.2.1 with ⟨t, ht⟩
            have h2dvd : (2 : ℤ) ∣ u₀ * w.v := ⟨t - (x₀ : ℤ) * w.u + (x₀ : ℤ) * w.v, by linarith⟩
            have hmod0 : (u₀ * w.v) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
            rw [Int.mul_emod, hu₀_odd] at hmod0
            exact ⟨w.v / 2, by omega⟩
          have hw_ne : w.v ≠ 0 := hv_ne_zero_m w hwm
          refine ⟨(false, posV w), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_eisenHalfEven]
            exact ⟨by rw [posV_norm]; exact hwm, posV_even_v hwe, posV_pos_v hw_ne⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hpos_z : posV z = z := by unfold posV; simp [hz.2.2]
            rw [← hpos_z]
            apply (posV_eq_iff
              (hv_ne_zero _ (by rw [EisensteinInt.norm_mul, hπ_norm, posV_norm, hwm]; exact_mod_cast hpm))
              (by omega)).mpr
            unfold posV
            split_ifs
            · exact Or.inl hw.symm
            · exact Or.inr (by rw [hw, mul_neg])
        · set w' := EisensteinInt.conj w
          have hw' : z = EisensteinInt.conj π₀ * w' := by
            have := congrArg EisensteinInt.conj hw
            simpa [w', EisensteinInt.conj_conj, EisensteinInt.conj_mul, mul_comm] using this
          have hwm : w'.norm = (m : ℤ) := by
            have h1 : z.norm = (EisensteinInt.conj π₀).norm * w'.norm := by
              rw [hw', EisensteinInt.norm_mul]
            rw [hz.1, EisensteinInt.norm_conj, hπ_norm] at h1
            have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            exact mul_left_cancel₀ hp0 (by rw [← h1]; exact_mod_cast hpm.symm)
          have hwe : Even w'.v := by
            have hv := congrArg EisensteinInt.v hw'
            simp only [π₀, EisensteinInt.conj_u, EisensteinInt.conj_v, EisensteinInt.mul_v, v₀] at hv
            rcases hz.2.1 with ⟨t, ht⟩
            have h2dvd : (2 : ℤ) ∣ (u₀ - 2 * (x₀ : ℤ)) * w'.v :=
              ⟨t + (x₀ : ℤ) * w'.u - (x₀ : ℤ) * w'.v, by linarith⟩
            have hodd' : (u₀ - 2 * (x₀ : ℤ)) % 2 = 1 := by omega
            have hmod0 : ((u₀ - 2 * (x₀ : ℤ)) * w'.v) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
            rw [Int.mul_emod, hodd'] at hmod0
            exact ⟨w'.v / 2, by omega⟩
          have hw_ne : w'.v ≠ 0 := hv_ne_zero_m w' hwm
          refine ⟨(true, posV w'), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_eisenHalfEven]
            exact ⟨by rw [posV_norm]; exact hwm, posV_even_v hwe, posV_pos_v hw_ne⟩
          · simp only [↓reduceIte]
            have hpos_z : posV z = z := by unfold posV; simp [hz.2.2]
            rw [← hpos_z]
            apply (posV_eq_iff
              (hv_ne_zero _
                (by rw [EisensteinInt.norm_mul, EisensteinInt.norm_conj, hπ_norm, posV_norm, hwm]
                    exact_mod_cast hpm))
              (by omega)).mpr
            unfold posV
            split_ifs
            · exact Or.inl hw'.symm
            · exact Or.inr (by rw [hw', mul_neg])
    have hcard_n := eisenHalfEven_card_eq_two_mul_atkin (by omega : n % 3 ≠ 0)
    rw [Finset.card_product] at hbij
    simp only [Finset.card_univ, Fintype.card_bool] at hbij
    have heq_card : (atkinSolutions3 n).card = (eisenHalfEven m).card := by omega
    rw [heq_card]
    exact eisenHalfEven_card_even_of_not_dvd_three hm3

/-- **Sieve of Atkin (2003) — Theorem 6.2**:
for any odd squarefree `n ≥ 2` with `n % 3 = 1` (in particular `n % 12 = 7`),
`n` is prime **if and only if** the number of positive integer solutions `(x, y)` to
`3 * x^2 + y^2 = n` is **odd**. -/
theorem atkin_3x2_add_y2_iff {n : ℕ} (hn2 : 2 ≤ n) (hsq : Squarefree n)
    (hn_odd : n % 2 = 1) (hmod : n % 3 = 1) :
    n.Prime ↔ Odd (atkinSolutions3 n).card := by
  constructor
  · intro hp
    rw [atkin_3x2_add_y2_prime hp hmod]
    exact odd_one
  · intro hodd
    by_contra hcomp
    have heven := atkin_3x2_add_y2_composite hn2 hsq hn_odd hmod hcomp
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- **Wheel-60 Specialization of Theorem 6.2**: on the four Wheel-60 strands
`r ∈ {7, 19, 31, 43}` (all `≡ 7 mod 12`), a squarefree stone `N = r + 60 * j ≥ 2` is prime
if and only if `3 * x^2 + y^2 = N` has an **odd** number of positive solutions. -/
theorem atkin_wheel60_form2_iff {r j : ℕ}
    (hr : r ∈ ({7, 19, 31, 43} : Finset ℕ))
    (hN2 : 2 ≤ r + 60 * j)
    (hsq : Squarefree (r + 60 * j)) :
    (r + 60 * j).Prime ↔ Odd (atkinSolutions3 (r + 60 * j)).card := by
  have hodd : (r + 60 * j) % 2 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hmod : (r + 60 * j) % 3 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  exact atkin_3x2_add_y2_iff hN2 hsq hodd hmod

/-! ## Concrete verified checks -/

/-- Primes `7 = 3·1² + 2²` and `19 = 3·1² + 4²` each have exact solution count `1` (odd). -/
example : (atkinSolutions3 7).card = 1 ∧ (atkinSolutions3 19).card = 1 :=
  ⟨atkin_3x2_add_y2_prime (by norm_num) (by decide),
   atkin_3x2_add_y2_prime (by norm_num) (by decide)⟩

/-- Squarefree composites `55 = 5·11` (0 solutions) and `91 = 7·13` (2 solutions) are even. -/
example : Even (atkinSolutions3 55).card ∧ Even (atkinSolutions3 91).card := by
  have hsq55 : Squarefree 55 := by
    change Squarefree (5 * 11)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  have hsq91 : Squarefree 91 := by
    change Squarefree (7 * 13)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  exact ⟨atkin_3x2_add_y2_composite (by decide) hsq55 (by decide) (by decide) (by norm_num),
         atkin_3x2_add_y2_composite (by decide) hsq91 (by decide) (by decide) (by norm_num)⟩

end Primorial
