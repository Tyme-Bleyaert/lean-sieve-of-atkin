/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open Filter Asymptotics Finset

namespace Primorial

noncomputable def wheel (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

lemma nth_prime_dvd_wheel {n i : ℕ} (hi : i < n) : Nat.nth Nat.Prime i ∣ wheel n := by
  exact Finset.dvd_prod_of_mem (fun i ↦ Nat.nth Nat.Prime i) (Finset.mem_range.mpr hi)

lemma wheel_pos (n : ℕ) : 0 < wheel n := by
  rw [wheel]
  exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos

lemma prime_coprime_wheel_of_forall_ne {p n : ℕ} (hp : p.Prime)
    (h : ∀ i < n, p ≠ Nat.nth Nat.Prime i) : p.Coprime (wheel n) := by
  rw [wheel, Nat.coprime_prod_right_iff]
  intro i hi
  exact (Nat.coprime_primes hp (Nat.prime_nth_prime i)).mpr
    (h i (Finset.mem_range.mp hi))

lemma prime_flow_decomposition {p n : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hseed : ∀ i < n, p ≠ Nat.nth Nat.Prime i) :
    ∃! r : ℕ, 1 ≤ r ∧ r < wheel n ∧ r.Coprime (wheel n) ∧
      ∃ j : ℕ, p = r + wheel n * j := by
  have hpM : p.Coprime (wheel n) := prime_coprime_wheel_of_forall_ne hp hseed
  have hrmod : (p % wheel n).Coprime (wheel n) :=
    (ZMod.coprime_mod_iff_coprime p (wheel n)).mpr hpM
  have htwo : 2 ∣ wheel n := by
    simpa using nth_prime_dvd_wheel (n := n) (i := 0) hn
  have hM2 : 2 ≤ wheel n := Nat.le_of_dvd (wheel_pos n) htwo
  have hrpos : 1 ≤ p % wheel n := by
    by_contra h
    have hr0 : p % wheel n = 0 := by omega
    rw [hr0, Nat.coprime_zero_left] at hrmod
    omega
  refine ⟨p % wheel n,
    ⟨hrpos, Nat.mod_lt _ (wheel_pos n), hrmod, ⟨p / wheel n,
      (Nat.mod_add_div p (wheel n)).symm⟩⟩, ?_⟩
  intro r hr
  obtain ⟨j, hpj⟩ := hr.2.2.2
  have hmod := congrArg (· % wheel n) hpj
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hr.2.1] using hmod.symm

lemma coprime_of_dvd_strand {M r q j : ℕ} (hr : r.Coprime M)
    (hq : q ∣ r + M * j) : M.Coprime q := by
  have hNM : (r + M * j).Coprime M := by
    simpa only [mul_comm M j] using (Nat.coprime_add_mul_right_left r M j).mpr hr
  exact (hNM.of_dvd_left hq).symm


def affineCollision (M r q j : ℕ) : Prop :=
  (j : ZMod q) = -(r : ZMod q) * (M : ZMod q)⁻¹

lemma dvd_iff_affineCollision {M r q j : ℕ} (hMq : M.Coprime q) :
    q ∣ r + M * j ↔ affineCollision M r q j := by
  have hM : IsUnit (M : ZMod q) := (ZMod.isUnit_iff_coprime M q).mpr hMq
  have hMinv : (M : ZMod q) * (M : ZMod q)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one M hMq
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    apply hM.mul_left_cancel
    calc
      (M : ZMod q) * (j : ZMod q) = -(r : ZMod q) := by linear_combination h
      _ = (M : ZMod q) * (-(r : ZMod q) * (M : ZMod q)⁻¹) := by
        calc
          -(r : ZMod q) = -(r : ZMod q) * ((M : ZMod q) * (M : ZMod q)⁻¹) := by
            rw [hMinv, mul_one]
          _ = (M : ZMod q) * (-(r : ZMod q) * (M : ZMod q)⁻¹) := by ring
  · intro h
    change (j : ZMod q) = -(r : ZMod q) * (M : ZMod q)⁻¹ at h
    rw [h]
    calc
      (r : ZMod q) + (M : ZMod q) * (-(r : ZMod q) * (M : ZMod q)⁻¹) =
          (r : ZMod q) + -(r : ZMod q) * ((M : ZMod q) * (M : ZMod q)⁻¹) := by ring
      _ = 0 := by rw [hMinv]; ring

def MaskVisible (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ q : ℕ, q.Prime → q * q ≤ n → ¬q ∣ n

lemma maskVisible_iff_prime {n : ℕ} : MaskVisible n ↔ n.Prime := by
  constructor
  · intro h
    rcases h with ⟨hn2, hmask⟩
    by_contra hn
    have hminprime := Nat.minFac_prime (by omega : n ≠ 1)
    have hle : Nat.minFac n * Nat.minFac n ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hn
    exact hmask _ hminprime hle (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hq hqq hqn
    have hqn' : q = n := ((Nat.dvd_prime hp).mp hqn).resolve_left hq.ne_one
    subst q
    nlinarith [hp.two_le]

lemma not_maskVisible_iff_exists_affineCollision {M r j : ℕ} (hr : r.Coprime M)
    (hN : 2 ≤ r + M * j) :
    ¬MaskVisible (r + M * j) ↔ ∃ q : ℕ, q.Prime ∧ q * q ≤ r + M * j ∧
      M.Coprime q ∧ affineCollision M r q j := by
  constructor
  · intro h
    have hnp : ¬(r + M * j).Prime := fun hp ↦ h (maskVisible_iff_prime.mpr hp)
    have hminprime := Nat.minFac_prime (by omega : r + M * j ≠ 1)
    have hle : Nat.minFac (r + M * j) * Nat.minFac (r + M * j) ≤ r + M * j := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < r + M * j) hnp
    have hdvd := Nat.minFac_dvd (r + M * j)
    have hMq := coprime_of_dvd_strand hr hdvd
    exact ⟨Nat.minFac (r + M * j), hminprime, hle, hMq,
      (dvd_iff_affineCollision hMq).mp hdvd⟩
  · rintro ⟨q, hq, hle, hMq, hcollision⟩ hvisible
    have hdvd : q ∣ r + M * j := (dvd_iff_affineCollision hMq).mpr hcollision
    exact hvisible.2 q hq hle hdvd

lemma prime_eq_residue_add_mod_mul (p M : ℕ) : p = p % M + M * (p / M) := by
  exact (Nat.mod_add_div p M).symm

lemma infinite_primes_on_strand {M r : ℕ} (hM : M ≠ 0) (hr : r < M)
    (hcoprime : r.Coprime M) :
    {p : ℕ | p.Prime ∧ ∃ j : ℕ, p = r + M * j}.Infinite := by
  refine Set.infinite_iff_exists_gt.mpr fun n ↦ ?_
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n hM hcoprime
  have hpmod : p % M = r := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod
  refine ⟨p, ⟨hp, ⟨p / M, ?_⟩⟩, hpn⟩
  calc
    p = p % M + M * (p / M) := prime_eq_residue_add_mod_mul p M
    _ = r + M * (p / M) := by rw [hpmod]

lemma strand_count_asymptotic {M r : ℕ} [NeZero M] (hcoprime : r.Coprime M) :
    (fun x : ℝ ↦ (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ r [MOD M]} : ℝ)) ~[atTop]
      fun x ↦ x / (Nat.totient M * Real.log x) :=
  Nat.isEquivalent_card_prime_modEq hcoprime

lemma strand_share_asymptotic {M r : ℕ} [NeZero M] (hcoprime : r.Coprime M) :
    (fun x : ℝ ↦ (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ r [MOD M]} : ℝ)) ~[atTop]
      fun x ↦ (Nat.totient M : ℝ)⁻¹ * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hφ : (Nat.totient M : ℝ) ≠ 0 :=
    mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have hscaled :
      (fun x : ℝ ↦ x / (Nat.totient M * Real.log x)) ~[atTop]
        (fun x ↦ (Nat.totient M : ℝ)⁻¹ * (Nat.primeCounting ⌊x⌋₊ : ℝ)) := by
    have h := (IsEquivalent.refl (u := fun _ : ℝ ↦ (Nat.totient M : ℝ)⁻¹)).mul
      Nat.isEquivalent_primeCounting.symm
    apply h.congr_left
    filter_upwards [] with x
    simp only [Pi.mul_apply]
    field_simp
  exact (strand_count_asymptotic hcoprime).trans hscaled

lemma strands_asymptotically_equal {M r s : ℕ} [NeZero M]
    (hr : r.Coprime M) (hs : s.Coprime M) :
    (fun x : ℝ ↦
      (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ r [MOD M]} : ℝ) /
        (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ s [MOD M]} : ℝ)) ~[atTop]
      fun _ ↦ 1 := by
  refine ((Nat.isEquivalent_card_prime_modEq hr).div
    (Nat.isEquivalent_card_prime_modEq hs)).congr_right ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hφ : (Nat.totient M : ℝ) ≠ 0 :=
    mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne'
  have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  simp only [Pi.div_apply]
  field_simp

lemma wheel_three : wheel 3 = 30 := by
  norm_num [wheel, Finset.prod_range_succ]

lemma totient_thirty : Nat.totient 30 = 8 := by
  decide

example : affineCollision 30 17 7 2 := by
  apply (dvd_iff_affineCollision (M := 30) (r := 17) (q := 7) (j := 2) (by decide)).mp
  norm_num

example : affineCollision 30 19 7 1 := by
  apply (dvd_iff_affineCollision (M := 30) (r := 19) (q := 7) (j := 1) (by decide)).mp
  norm_num

example : 17 + 30 * 2 = 77 ∧ 19 + 30 * 1 = 49 := by
  norm_num

end Primorial
