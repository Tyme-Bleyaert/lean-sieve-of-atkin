/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wheel-30 Jumping, O(1) Survivor Counting, and Zero-Prior-Primes Primality Tests

This module upgrades the noncomputable wheel formulation in `NextPrime.lean` along two axes:

1. **O(1) Wheel-30 geometry (`phi30`, `nextWheel30`)**:
   - `phi30 x` counts integers in `{1, ..., x}` coprime to `30` in constant time, serving as the
     exact Wheel-30 base case for Meissel–Lehmer prime counting (`MeisselShortcut.lean`).
   - `nextWheel30 x` jumps directly to the next integer `> x` on one of the 8 active Wheel-30
     strands (`{1, 7, 11, 13, 17, 19, 23, 29}`), skipping 22 of every 30 integers while never
     skipping a prime `> 5`.

2. **Zero-prior-primes algebraic primality (`modPow`, `isStrongWitness`, `prime_of_proth`,
   `prime_of_lucas_modPow`)**:
   - Replaces trial division by waves up to `√n` (and eliminates the exponential primorial input
     `P_n#`) with `O(log n)` binary modular exponentiation.
   - Proves unconditional soundness of the Miller–Rabin strong-witness compositeness test.
   - Proves Proth's theorem and wraps Lucas's primality test using computable `modPow`.
-/

namespace Primorial

/-! ## Part 1: Wheel-30 O(1) mask, survivor counter, and strand jumper -/

/-- Computable Wheel-30 coprimality check (`gcd(x, 30) = 1`). -/
def wheel30Mask (x : ℕ) : Bool :=
  x % 2 != 0 && x % 3 != 0 && x % 5 != 0

private lemma coprime_30_iff_mod (x : ℕ) : x.Coprime 30 ↔ (x % 30).Coprime 30 := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm x 30, Nat.gcd_rec 30 x]

private lemma wheel30Mask_mod (x : ℕ) : wheel30Mask x = wheel30Mask (x % 30) := by
  simp only [wheel30Mask]
  have h2 : x % 30 % 2 = x % 2 := by omega
  have h3 : x % 30 % 3 = x % 3 := by omega
  have h5 : x % 30 % 5 = x % 5 := by omega
  rw [h2, h3, h5]

private lemma wheel30Mask_eq_true_iff_lt (r : ℕ) (hr : r < 30) :
    wheel30Mask r = true ↔ r.Coprime 30 := by
  revert r
  decide

/-- `wheel30Mask x = true` holds if and only if `x` is coprime to `30`. -/
theorem wheel30Mask_eq_true_iff (x : ℕ) : wheel30Mask x = true ↔ x.Coprime 30 := by
  rw [wheel30Mask_mod, coprime_30_iff_mod]
  exact wheel30Mask_eq_true_iff_lt (x % 30) (Nat.mod_lt x (by decide))

/-- Number of integers in `{1, ..., r}` coprime to `30`, for `r < 30` (O(1) lookup). -/
def phi30Rem (r : ℕ) : ℕ :=
  if r < 1 then 0
  else if r < 7 then 1
  else if r < 11 then 2
  else if r < 13 then 3
  else if r < 17 then 4
  else if r < 19 then 5
  else if r < 23 then 6
  else if r < 29 then 7
  else 8

/-- O(1) count of integers in `{1, ..., x}` coprime to `30` (Legendre `φ(x, 3)`). -/
def phi30 (x : ℕ) : ℕ :=
  (x / 30) * 8 + phi30Rem (x % 30)

private lemma phi30Rem_step :
    ∀ r < 29, phi30Rem (r + 1) = phi30Rem r + if (r + 1).Coprime 30 then 1 else 0 := by
  decide

lemma phi30_succ (x : ℕ) :
    phi30 (x + 1) = phi30 x + if (x + 1).Coprime 30 then 1 else 0 := by
  have hlt : x % 30 < 30 := Nat.mod_lt x (by decide)
  by_cases h29 : x % 30 < 29
  · have hdiv : (x + 1) / 30 = x / 30 := by omega
    have hmod : (x + 1) % 30 = x % 30 + 1 := by omega
    have hcop : (x + 1).Coprime 30 ↔ (x % 30 + 1).Coprime 30 := by
      rw [coprime_30_iff_mod, hmod]
    simp only [phi30, hdiv, hmod, hcop, phi30Rem_step (x % 30) h29]
    omega
  · have hr : x % 30 = 29 := by omega
    have hdiv : (x + 1) / 30 = x / 30 + 1 := by omega
    have hmod : (x + 1) % 30 = 0 := by omega
    have hncop : ¬(x + 1).Coprime 30 := by
      rw [coprime_30_iff_mod, hmod]
      decide
    simp [phi30, hdiv, hmod, hr, phi30Rem, hncop]
    omega

/-- `phi30 x` is the exact count of integers in `{1, ..., x}` coprime to `30`. -/
theorem phi30_eq_card (x : ℕ) :
    phi30 x = (Finset.filter (fun m => m.Coprime 30) (Finset.Icc 1 x)).card := by
  induction x with
  | zero =>
      simp [phi30, phi30Rem]
  | succ x ih =>
      rw [phi30_succ, ih]
      have hIcc : Finset.Icc 1 (x + 1) = insert (x + 1) (Finset.Icc 1 x) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : x + 1 ∉ Finset.Icc 1 x := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
      · omega

/-- O(1) distance from residue `r < 30` to the next active Wheel-30 residue strictly above `r`. -/
def wheel30Gap (r : ℕ) : ℕ :=
  if r < 1 then 1 - r
  else if r < 7 then 7 - r
  else if r < 11 then 11 - r
  else if r < 13 then 13 - r
  else if r < 17 then 17 - r
  else if r < 19 then 19 - r
  else if r < 23 then 23 - r
  else if r < 29 then 29 - r
  else 2

/-- O(1) jump to the least integer strictly greater than `x` that is coprime to `30`. -/
def nextWheel30 (x : ℕ) : ℕ :=
  x + wheel30Gap (x % 30)

private lemma wheel30Gap_pos : ∀ r < 30, 0 < wheel30Gap r := by decide

private lemma wheel30Gap_coprime : ∀ r < 30, (r + wheel30Gap r).Coprime 30 := by decide

private lemma wheel30Gap_minimal :
    ∀ r < 30, ∀ d < wheel30Gap r, 0 < d → ¬(r + d).Coprime 30 := by decide

theorem lt_nextWheel30 (x : ℕ) : x < nextWheel30 x := by
  have := wheel30Gap_pos (x % 30) (Nat.mod_lt x (by decide))
  unfold nextWheel30
  omega

theorem nextWheel30_coprime (x : ℕ) : (nextWheel30 x).Coprime 30 := by
  rw [coprime_30_iff_mod]
  have hmod : nextWheel30 x % 30 = (x % 30 + wheel30Gap (x % 30)) % 30 := by
    unfold nextWheel30
    omega
  rw [hmod, ← coprime_30_iff_mod]
  exact wheel30Gap_coprime (x % 30) (Nat.mod_lt x (by decide))

/-- `nextWheel30 x` is the *least* integer strictly greater than `x` coprime to `30`. -/
theorem nextWheel30_le_of_coprime {x y : ℕ} (hxy : x < y) (hy : y.Coprime 30) :
    nextWheel30 x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hd_pos : 0 < y - x := by omega
  have hd_lt : y - x < wheel30Gap (x % 30) := by
    unfold nextWheel30 at hlt
    omega
  have hncop := wheel30Gap_minimal (x % 30) (Nat.mod_lt x (by decide)) (y - x) hd_lt hd_pos
  apply hncop
  rw [coprime_30_iff_mod]
  have hmod : (x % 30 + (y - x)) % 30 = y % 30 := by omega
  rw [hmod, ← coprime_30_iff_mod]
  exact hy

/-- Every prime greater than `5` is coprime to `30`. -/
lemma prime_coprime_30 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) : p.Coprime 30 := by
  rw [← wheel30Mask_eq_true_iff]
  simp only [wheel30Mask, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h2
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
    have := (Nat.dvd_prime hp).mp hd
    omega
  · intro h3
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    have := (Nat.dvd_prime hp).mp hd
    omega
  · intro h5
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h5
    have := (Nat.dvd_prime hp).mp hd
    omega

/-- Wheel-30 jumping never skips a prime above `5`. -/
theorem nextWheel30_le_prime {x p : ℕ} (hx : 5 ≤ x) (hxp : x < p) (hp : p.Prime) :
    nextWheel30 x ≤ p :=
  nextWheel30_le_of_coprime hxp (prime_coprime_30 hp (by omega))

/-! ### Backward Wheel-30 strand hopping (`prevWheel30`) and mirror symmetry -/

/-- Mirror symmetry of Wheel-30: `r` is an active strand iff `30 - r` is an active strand. -/
theorem wheel30_mirror_coprime :
    ∀ r ≤ 30, (30 - r).Coprime 30 ↔ r.Coprime 30 := by
  decide

/-- O(1) distance downward from residue `r < 30` to the largest active Wheel-30 residue `< r`
(wrapping around `0` and `1` to `29`). -/
def wheel30PrevGap (r : ℕ) : ℕ :=
  if r = 0 then 1
  else if r = 1 then 2
  else if r ≤ 7 then r - 1
  else if r ≤ 11 then r - 7
  else if r ≤ 13 then r - 11
  else if r ≤ 17 then r - 13
  else if r ≤ 19 then r - 17
  else if r ≤ 23 then r - 19
  else r - 23

/-- O(1) backward hop to the largest integer strictly less than `x` that is coprime to `30`
(valid for all `x ≥ 2`). -/
def prevWheel30 (x : ℕ) : ℕ :=
  x - wheel30PrevGap (x % 30)

private lemma wheel30PrevGap_pos : ∀ r < 30, 0 < wheel30PrevGap r := by decide

private lemma wheel30PrevGap_le_add_thirty :
    ∀ r < 30, wheel30PrevGap r ≤ r + 30 ∧
      ((r + 30) - wheel30PrevGap r).Coprime 30 := by decide

private lemma wheel30PrevGap_le_self_of_two_le :
    ∀ r < 30, 2 ≤ r → wheel30PrevGap r ≤ r - 1 := by decide

private lemma wheel30PrevGap_minimal :
    ∀ r < 30, ∀ d < wheel30PrevGap r, 0 < d → ¬((r + 30) - d).Coprime 30 := by decide

theorem prevWheel30_lt {x : ℕ} (hx : 2 ≤ x) : prevWheel30 x < x := by
  have hpos := wheel30PrevGap_pos (x % 30) (Nat.mod_lt x (by decide))
  unfold prevWheel30
  omega

theorem one_le_prevWheel30 {x : ℕ} (hx : 2 ≤ x) : 1 ≤ prevWheel30 x := by
  have hlt := Nat.mod_lt x (by decide : 0 < 30)
  by_cases h2 : 2 ≤ x % 30
  · have hle := wheel30PrevGap_le_self_of_two_le (x % 30) hlt h2
    unfold prevWheel30
    omega
  · have hq : 1 ≤ x / 30 := by omega
    have hgap : wheel30PrevGap (x % 30) ≤ 2 := by
      have : x % 30 = 0 ∨ x % 30 = 1 := by omega
      rcases this with h | h <;> simp [h, wheel30PrevGap]
    unfold prevWheel30
    omega

theorem prevWheel30_coprime {x : ℕ} (hx : 2 ≤ x) : (prevWheel30 x).Coprime 30 := by
  have hlt := Nat.mod_lt x (by decide : 0 < 30)
  have hspec := (wheel30PrevGap_le_add_thirty (x % 30) hlt).2
  have hle_x : wheel30PrevGap (x % 30) < x := by
    have := one_le_prevWheel30 hx
    unfold prevWheel30 at this
    omega
  rw [coprime_30_iff_mod]
  have hmod : prevWheel30 x % 30 = ((x % 30 + 30) - wheel30PrevGap (x % 30)) % 30 := by
    have hgap_le := (wheel30PrevGap_le_add_thirty (x % 30) hlt).1
    unfold prevWheel30
    omega
  rw [hmod, ← coprime_30_iff_mod]
  exact hspec

/-- `prevWheel30 x` is the *largest* integer strictly less than `x` coprime to `30`. -/
theorem le_prevWheel30_of_coprime {x y : ℕ} (hyx : y < x) (hy : y.Coprime 30) :
    y ≤ prevWheel30 x := by
  have hy1 : 1 ≤ y := by
    by_contra hy0
    have : y = 0 := by omega
    subst this
    exact (by decide : ¬Nat.Coprime 0 30) hy
  have hx2 : 2 ≤ x := by omega
  by_contra hlt
  push Not at hlt
  have hgap_lt_x : wheel30PrevGap (x % 30) < x := by
    have := one_le_prevWheel30 hx2
    unfold prevWheel30 at this
    omega
  have hd_pos : 0 < x - y := by omega
  have hd_lt : x - y < wheel30PrevGap (x % 30) := by
    unfold prevWheel30 at hlt
    omega
  have hncop := wheel30PrevGap_minimal (x % 30) (Nat.mod_lt x (by decide)) (x - y) hd_lt hd_pos
  apply hncop
  rw [coprime_30_iff_mod]
  have hgap_le := (wheel30PrevGap_le_add_thirty (x % 30) (Nat.mod_lt x (by decide))).1
  have hmod : ((x % 30 + 30) - (x - y)) % 30 = y % 30 := by omega
  rw [hmod, ← coprime_30_iff_mod]
  exact hy

/-- Backward Wheel-30 strand hopping never skips a prime above `5`. -/
theorem prime_le_prevWheel30 {x p : ℕ} (hp5 : 5 < p) (hpx : p < x) (hp : p.Prime) :
    p ≤ prevWheel30 x :=
  le_prevWheel30_of_coprime hpx (prime_coprime_30 hp hp5)

/-- Forward-then-backward hopping is the identity on every active Wheel-30 stone. -/
theorem prevWheel30_nextWheel30 {x : ℕ} (hx : x.Coprime 30) :
    prevWheel30 (nextWheel30 x) = x := by
  have hx1 : 1 ≤ x := by
    by_contra h0
    have : x = 0 := by omega
    subst this
    exact (by decide : ¬Nat.Coprime 0 30) hx
  have hnx2 : 2 ≤ nextWheel30 x := by have := lt_nextWheel30 x; omega
  apply le_antisymm
  · by_contra hgt
    have hlt1 : x < prevWheel30 (nextWheel30 x) := by omega
    have hle := nextWheel30_le_of_coprime hlt1 (prevWheel30_coprime hnx2)
    have hlt2 := prevWheel30_lt hnx2
    omega
  · exact le_prevWheel30_of_coprime (lt_nextWheel30 x) hx

/-- Backward-then-forward hopping is the identity on every active Wheel-30 stone `≥ 2`. -/
theorem nextWheel30_prevWheel30 {x : ℕ} (hx : x.Coprime 30) (hx2 : 2 ≤ x) :
    nextWheel30 (prevWheel30 x) = x := by
  apply le_antisymm
  · exact nextWheel30_le_of_coprime (prevWheel30_lt hx2) hx
  · by_contra hlt
    have hlt1 : nextWheel30 (prevWheel30 x) < x := by omega
    have hle := le_prevWheel30_of_coprime hlt1 (nextWheel30_coprime (prevWheel30 x))
    have hlt2 := lt_nextWheel30 (prevWheel30 x)
    omega

/-! ## Part 2: Computable O(log e) binary modular exponentiation -/

/-- Fuel-indexed binary modular exponentiation (structurally recursive for fast kernel reduction). -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m
      else
        let half := modPowAux fuel a (e / 2) m
        let sq := (half * half) % m
        if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- Binary modular exponentiation computing `a ^ e % m` in `O(log e)` multiplications. -/
def modPow (a e m : ℕ) : ℕ :=
  modPowAux (Nat.log2 e + 1) a e m

private lemma modPowAux_eq (fuel a e m : ℕ) (hfuel : e < 2 ^ fuel) :
    modPowAux fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
      have he : e = 0 := by simp at hfuel; omega
      subst he; simp [modPowAux]
  | succ fuel ih =>
      unfold modPowAux
      split_ifs with he hpar
      · subst he; simp
      · have hlt : e / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hfuel
          omega
        have hih := ih (e / 2) hlt
        have heq : e = e / 2 + e / 2 := by omega
        dsimp only
        rw [hih]
        conv_rhs => rw [heq, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hlt : e / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hfuel
          omega
        have hih := ih (e / 2) hlt
        have heq : e = e / 2 + e / 2 + 1 := by omega
        dsimp only
        rw [hih]
        conv_rhs => rw [heq, pow_succ, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

/-- Correctness of `modPow`: it computes the exact modular power `a ^ e % m`. -/
theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  apply modPowAux_eq
  by_cases he : e = 0
  · subst he; simp
  · exact (Nat.log2_lt he).mp (Nat.lt_succ_self _)

/-! ## Part 3: Unconditional Miller–Rabin strong-witness soundness (zero prior primes) -/

/-- Fuel-indexed `splitTwo` (structurally recursive for fast kernel reduction). -/
def splitTwoAux : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
      if m = 0 then (0, 0)
      else if m % 2 = 0 then
        let (s, d) := splitTwoAux fuel (m / 2)
        (s + 1, d)
      else (0, m)

/-- Factor out all powers of `2` from `m`: returns `(s, d)` with `2 ^ s * d = m`. -/
def splitTwo (m : ℕ) : ℕ × ℕ :=
  splitTwoAux (Nat.log2 m + 1) m

private lemma splitTwoAux_spec (fuel m : ℕ) :
    2 ^ (splitTwoAux fuel m).1 * (splitTwoAux fuel m).2 = m := by
  induction fuel generalizing m with
  | zero => simp [splitTwoAux]
  | succ fuel ih =>
      unfold splitTwoAux
      split_ifs with hm hpar
      · subst hm; simp
      · have hih := ih (m / 2)
        dsimp only
        rw [pow_succ', mul_assoc, hih]
        omega
      · simp

theorem splitTwo_spec (m : ℕ) :
    2 ^ (splitTwo m).1 * (splitTwo m).2 = m :=
  splitTwoAux_spec _ m

/-- Repeated squaring loop checking whether `x^(2^i) ≡ n - 1 (mod n)` for some `i < s`. -/
def hasNegOneSquare (x n : ℕ) : ℕ → Bool
  | 0 => false
  | s + 1 => if x = n - 1 then true else hasNegOneSquare ((x * x) % n) n s

private lemma hasNegOneSquare_eq_false_of_lt {x n s : ℕ} (hn : 0 < n) (hx : x < n)
    (h : hasNegOneSquare x n s = false) :
    ∀ i < s, (x ^ (2 ^ i)) % n ≠ n - 1 := by
  induction s generalizing x with
  | zero =>
      intro i hi
      omega
  | succ s ih =>
      unfold hasNegOneSquare at h
      split_ifs at h with hxeq
      intro i hi
      cases i with
      | zero =>
          simp only [pow_zero, pow_one, Nat.mod_eq_of_lt hx]
          exact hxeq
      | succ i =>
          have hstep := ih (Nat.mod_lt _ hn) h i (Nat.lt_of_succ_lt_succ hi)
          have hpow : ((x * x) % n) ^ (2 ^ i) % n = x ^ (2 ^ (i + 1)) % n := by
            rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']
          rwa [hpow] at hstep

/-- Computable Miller–Rabin strong-compositeness test for base `a` on candidate `n`.
Uses `O(log n)` multiplications and ZERO prior primes. -/
def isStrongWitness (a n : ℕ) : Bool :=
  let (s, d) := splitTwo (n - 1)
  let x := modPow a d n
  if x == 1 then false
  else !hasNegOneSquare x n s

private lemma pow_two_pow_eq_one_cases {K : Type*} [CommRing K] [IsDomain K]
    {u : K} : ∀ s : ℕ, u ^ (2 ^ s) = 1 → u = 1 ∨ ∃ i < s, u ^ (2 ^ i) = -1
  | 0, h => Or.inl (by simpa using h)
  | s + 1, h => by
      have hsq : (u ^ (2 ^ s)) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ]
        exact h
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rcases pow_two_pow_eq_one_cases s h1 with rfl | ⟨i, hi, hi1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hi1⟩
      · exact Or.inr ⟨s, Nat.lt_succ_self s, hm1⟩

/-- **Unconditional Miller–Rabin Soundness**: if `isStrongWitness a n = true` for any base
`1 ≤ a < n` (with `n ≥ 2`), then `n` is guaranteed composite. Zero prior primes required. -/
theorem not_prime_of_isStrongWitness {a n : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a) (han : a < n)
    (hw : isStrongWitness a n = true) : ¬n.Prime := by
  intro hp
  have : Fact n.Prime := ⟨hp⟩
  have hn0 : 0 < n := by omega
  unfold isStrongWitness at hw
  set sd := splitTwo (n - 1) with hsd
  set s := sd.1
  set d := sd.2
  have hsd_eq : 2 ^ s * d = n - 1 := by
    simpa [s, d, hsd] using splitTwo_spec (n - 1)
  set x := modPow a d n with hx_def
  have hx_eq : x = a ^ d % n := modPow_eq a d n
  have hx_lt : x < n := by rw [hx_eq]; exact Nat.mod_lt _ hn0
  simp only [beq_iff_eq] at hw
  split_ifs at hw with hx1
  have hno := hasNegOneSquare_eq_false_of_lt hn0 hx_lt (by simpa using hw)
  have ha_ne : (a : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ a := (ZMod.natCast_eq_zero_iff a n).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hflt : (a : ZMod n) ^ (n - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
  have hupow : ((a : ZMod n) ^ d) ^ (2 ^ s) = 1 := by
    rw [← pow_mul, mul_comm d (2 ^ s), hsd_eq]
    exact hflt
  rcases pow_two_pow_eq_one_cases s hupow with hu1 | ⟨i, hi, hum1⟩
  · apply hx1
    have hcast : ((a ^ d % n : ℕ) : ZMod n) = (1 : ZMod n) := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
      exact hu1
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_one] at hval
    rw [← hx_def, hx_eq]
    exact hval
  · apply hno i hi
    have hcast : (((x ^ (2 ^ i) % n : ℕ)) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [ZMod.natCast_mod, Nat.cast_pow, hx_eq, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul]
      have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hneg]
      simpa [pow_mul] using hum1
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_natCast] at hval
    rwa [Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval

/-! ## Part 4: Algebraic primality certificates without trial division (Lucas & Proth) -/

/-- Lucas's converse of Fermat using computable `modPow`: if `modPow a (p - 1) p = 1` and
`modPow a ((p - 1) / q) p ≠ 1` for every prime `q ∣ p - 1`, then `p` is prime. -/
theorem prime_of_lucas_modPow {p a : ℕ} (hp2 : 2 ≤ p)
    (h1 : modPow a (p - 1) p = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → modPow a ((p - 1) / q) p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have hmod := modPow_eq a (p - 1) p
    rw [h1] at hmod
    have hcast : ((a ^ (p - 1) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [← hmod, Nat.cast_one]
    simpa [ZMod.natCast_mod, Nat.cast_pow] using hcast
  · intro q hq hqd heq
    apply hd q hq hqd
    have hcast : ((a ^ ((p - 1) / q) % p : ℕ) : ZMod p) = (1 : ZMod p) := by
      simpa [ZMod.natCast_mod, Nat.cast_pow] using heq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_one] at hval
    rw [modPow_eq]
    exact hval

private lemma two_pow_dvd_of_dvd_mul_not_dvd {m k s : ℕ} (hs : 1 ≤ s)
    (hdvd : m ∣ k * 2 ^ s) (hndvd : ¬m ∣ k * 2 ^ (s - 1)) : 2 ^ s ∣ m := by
  by_contra hnot
  -- Factor out `2^(padicValNat 2 m)` from `m`; since `2^s ∤ m`, its 2-valuation is `< s`.
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    exact hnot (dvd_zero _)
  set t := m.factorization 2
  have ht_lt : t < s := by
    by_contra hge
    apply hnot
    have h1 : 2 ^ s ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
    exact h1.trans (Nat.ordProj_dvd m 2)
  have hpow_dvd : 2 ^ t ∣ m := Nat.ordProj_dvd m 2
  obtain ⟨u, hm_eq⟩ := hpow_dvd
  have hu_odd : ¬2 ∣ u := by
    intro h2u
    have h2t1 : 2 ^ (t + 1) ∣ m := by
      rw [hm_eq, pow_succ]
      rcases h2u with ⟨v, rfl⟩
      exact ⟨v, by ring⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp h2t1
    omega
  have hu_cop : u.Coprime (2 ^ s) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).symm).pow_right s
  have hu_dvd_mul : u ∣ k * 2 ^ s := (dvd_mul_left u (2 ^ t)).trans (hm_eq ▸ hdvd)
  have hu_dvd_k : u ∣ k := hu_cop.dvd_of_dvd_mul_right hu_dvd_mul
  have h2t_dvd : 2 ^ t ∣ 2 ^ (s - 1) := Nat.pow_dvd_pow 2 (by omega)
  apply hndvd
  rw [hm_eq, mul_comm (2 ^ t) u]
  exact mul_dvd_mul hu_dvd_k h2t_dvd

/-- **Proth's Theorem** (computable `modPow` form): for `n = k * 2^s + 1` with `0 < k < 2^s`,
a SINGLE modular exponentiation `a ^ ((n - 1) / 2) ≡ n - 1 (mod n)` proves `n` is prime —
zero trial division and zero prior primes required. -/
theorem prime_of_proth {k s a : ℕ} (hk0 : 0 < k) (hks : k < 2 ^ s) (hs : 1 ≤ s)
    (hw : modPow a (k * 2 ^ (s - 1)) (k * 2 ^ s + 1) = k * 2 ^ s) :
    (k * 2 ^ s + 1).Prime := by
  set n := k * 2 ^ s + 1 with hn_def
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ s := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
    nlinarith
  have hn_odd : Odd n := by
    have h2 : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨c, hc⟩
    exact ⟨k * c, by rw [hn_def, hc]; ring⟩
  by_contra hnot
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p * p ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnot
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    rw [hp2] at hpn
    rcases hn_odd with ⟨t, ht⟩
    rcases hpn with ⟨c, hc⟩
    omega
  have hp_gt_two : 2 < p := by
    have := hp.two_le
    omega
  -- Reduce the congruence mod n to ZMod p via `p ∣ n`.
  have hpow_mod_n : a ^ (k * 2 ^ (s - 1)) % n = n - 1 := by
    have := modPow_eq a (k * 2 ^ (s - 1)) n
    rw [hw] at this
    omega
  have hpow_zmod_p : (a : ZMod p) ^ (k * 2 ^ (s - 1)) = -1 := by
    have hdiv : n ∣ a ^ (k * 2 ^ (s - 1)) + 1 := by
      have hmod1 : (a ^ (k * 2 ^ (s - 1)) + 1) % n = 0 := by
        rw [Nat.add_mod, hpow_mod_n]
        have : n - 1 + 1 % n = n := by
          rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
          omega
        rw [this, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod1
    have hpdiv : p ∣ a ^ (k * 2 ^ (s - 1)) + 1 := hpn.trans hdiv
    have h0 : ((a ^ (k * 2 ^ (s - 1)) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hpdiv
    push_cast at h0
    linear_combination h0
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpow_full : (a : ZMod p) ^ (k * 2 ^ s) = 1 := by
    have hexp : k * 2 ^ s = k * 2 ^ (s - 1) * 2 := by
      have hpow : 2 ^ s = 2 ^ (s - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
      rw [hpow, mul_assoc]
    rw [hexp, pow_mul, hpow_zmod_p]
    ring
  have ha_ne_zero : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hpow_full
    exact zero_ne_one hpow_full
  set m := orderOf (a : ZMod p)
  have hm_dvd_full : m ∣ k * 2 ^ s := orderOf_dvd_of_pow_eq_one hpow_full
  have hm_ndvd_half : ¬m ∣ k * 2 ^ (s - 1) := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hpow_zmod_p] at this
    exact hneg_ne_one this
  have h2s_dvd_m : 2 ^ s ∣ m := two_pow_dvd_of_dvd_mul_not_dvd hs hm_dvd_full hm_ndvd_half
  have hm_dvd_pm1 : m ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne_zero)
  have h2s_dvd_pm1 : 2 ^ s ∣ p - 1 := h2s_dvd_m.trans hm_dvd_pm1
  have h2s_le_pm1 : 2 ^ s ≤ p - 1 := Nat.le_of_dvd (by omega) h2s_dvd_pm1
  have hp_gt : 2 ^ s < p := by omega
  -- Then `p^2 > (2^s)^2 ≥ 2^s * (k + 1) = k * 2^s + 2^s ≥ k * 2^s + 1 = n`, contradiction!
  have h2s_ge_k1 : k + 1 ≤ 2 ^ s := hks
  nlinarith

/-! ## Concrete verified demonstrations -/

/-- `phi30` matches exact Wheel-30 counts on sample inputs. -/
example : phi30 30 = 8 ∧ phi30 100 = 26 ∧ phi30 1000 = 266 := by decide

/-- `nextWheel30` and `prevWheel30` hop symmetrically across the 8 active strands of Wheel-30. -/
example : nextWheel30 7 = 11 ∧ nextWheel30 11 = 13 ∧ nextWheel30 29 = 31 := by decide
example : prevWheel30 31 = 29 ∧ prevWheel30 29 = 23 ∧ prevWheel30 13 = 11 ∧ prevWheel30 7 = 1 := by decide

/-- Zero-prior-primes compositeness certificate: `341 = 11 * 31` is composite (witnessed by `a = 3`). -/
example : ¬(341 : ℕ).Prime :=
  not_prime_of_isStrongWitness (a := 3) (n := 341) (by decide) (by decide) (by decide) (by decide)

/-- Zero-prior-primes Proth primality certificate: `3 * 2^12 + 1 = 12289` is prime
via ONE modular exponentiation (base `a = 11`), zero trial division! -/
example : (3 * 2 ^ 12 + 1).Prime :=
  prime_of_proth (k := 3) (s := 12) (a := 11) (by decide) (by decide) (by decide) (by decide)

end Primorial

