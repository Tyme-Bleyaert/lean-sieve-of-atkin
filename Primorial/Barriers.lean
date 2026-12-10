/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Primorial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Primorial

/-!
# Algebraic and Asymptotic Barriers to Wheel-Mask Shortcuts

This module formalizes the core obstructions from Doc 2 (*Predicting Wheel-30 Prime Masks*):

1. **Aperiodicity of Every Active Strand (`not_eventually_periodic_strand_prime`)**:
   For any positive modulus `M` and coprime residue `r < M`, the prime-visibility mask
   `j ↦ (r + M * j).Prime` is never eventually periodic.

2. **Goldbach's Theorem (`no_poly_all_primes`)**:
   No non-constant polynomial `f : ℤ[X]` produces only primes (even eventually).

3. **Exponential Explosion of Stacked Wheel-30 Waves (`log_wavePeriod30_asymptotic`,
   `wavePeriod30_eventually_gt_sq`)**:
   The combined period `Λ(B) = ∏_{7 ≤ q ≤ B} q = primorial B / 30` satisfies
   `log (Λ(B)) ~ B` as `B → ∞`, so `Λ(B)` eventually dwarfs the valid range `B² = N`.
-/

open scoped BigOperators Polynomial Topology
open Filter Asymptotics

namespace Primorial

/-! ## Part 1: Aperiodicity of every active Wheel strand -/

/-- For any positive modulus `M` and coprime residue `r < M`, the prime indicator along
strand `j ↦ r + M * j` is **never eventually periodic**. -/
theorem not_eventually_periodic_strand_prime {M r : ℕ}
    (hM : 0 < M) (hr : r < M) (hcop : r.Coprime M) :
    ¬∃ J₀ T : ℕ, 0 < T ∧ ∀ j : ℕ, J₀ ≤ j →
      ((r + M * (j + T)).Prime ↔ (r + M * j).Prime) := by
  rintro ⟨J₀, T, hT, hper⟩
  have hper_mul : ∀ k j : ℕ, J₀ ≤ j → ((r + M * (j + k * T)).Prime ↔ (r + M * j).Prime) := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
        intro j hj
        have hstep : j + (k + 1) * T = (j + k * T) + T := by ring
        rw [hstep, hper (j + k * T) (by omega), ih j hj]
  -- Pick a prime `p = r + M * j` on the strand with `p > r + M * J₀` (so `j ≥ J₀`).
  have hinf := infinite_primes_on_strand (Nat.pos_iff_ne_zero.mp hM) hr hcop
  obtain ⟨p, ⟨hp, j, hpj⟩, hpgt⟩ := Set.infinite_iff_exists_gt.mp hinf (r + M * J₀)
  have hj_ge : J₀ ≤ j := by
    have : M * J₀ < M * j := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left this)
  -- At index `j + p * T`, the strand value factors as `p * (1 + M * T)`, which is composite!
  have hfac : r + M * (j + p * T) = p * (1 + M * T) := by
    calc
      r + M * (j + p * T) = (r + M * j) + M * p * T := by ring
      _ = p + M * p * T := by rw [← hpj]
      _ = p * (1 + M * T) := by ring
  have hcomp : ¬(r + M * (j + p * T)).Prime := by
    rw [hfac]
    have hMT : 1 + M * T ≠ 1 := by
      have : 0 < M * T := Nat.mul_pos hM hT
      omega
    exact Nat.not_prime_mul hp.ne_one hMT
  have hprime_shift : (r + M * (j + p * T)).Prime :=
    (hper_mul p j hj_ge).mpr (hpj ▸ hp)
  exact hcomp hprime_shift

/-- Specialization to the 8 active strands of Wheel-30. -/
theorem not_eventually_periodic_wheel30 {r : ℕ} (hr : r < 30) (hcop : r.Coprime 30) :
    ¬∃ J₀ T : ℕ, 0 < T ∧ ∀ j : ℕ, J₀ ≤ j →
      ((r + 30 * (j + T)).Prime ↔ (r + 30 * j).Prime) :=
  not_eventually_periodic_strand_prime (by decide) hr hcop

/-! ## Part 2: Goldbach's Theorem (no non-constant polynomial outputs only primes) -/

/-- **Goldbach's Theorem**: no non-constant polynomial `f : ℤ[X]` produces only primes
for all sufficiently large natural inputs. -/
theorem no_poly_all_primes (f : ℤ[X]) (hdeg : 0 < f.natDegree) :
    ¬∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → (f.eval (n : ℤ)).natAbs.Prime := by
  rintro ⟨N₀, hall⟩
  set p : ℕ := (f.eval (N₀ : ℤ)).natAbs with hp_def
  have hp : p.Prime := hall N₀ le_rfl
  have hp_pos : 0 < p := hp.pos
  have hp_dvd_f0 : (p : ℤ) ∣ f.eval (N₀ : ℤ) := by
    rw [hp_def]
    exact Int.natAbs_dvd.mpr dvd_rfl
  -- For every `k : ℕ`, `p ∣ f(N₀ + k * p)`, so primality forces `|f(N₀ + k * p)| = p`.
  have hval_eq : ∀ k : ℕ, f.eval ((N₀ + k * p : ℕ) : ℤ) = (p : ℤ) ∨
      f.eval ((N₀ + k * p : ℕ) : ℤ) = -(p : ℤ) := by
    intro k
    have hsub_dvd :
        (((N₀ + k * p : ℕ) : ℤ) - (N₀ : ℤ)) ∣
          f.eval ((N₀ + k * p : ℕ) : ℤ) - f.eval (N₀ : ℤ) :=
      Polynomial.sub_dvd_eval_sub _ _ f
    have hp_dvd_diff : (p : ℤ) ∣ (((N₀ + k * p : ℕ) : ℤ) - (N₀ : ℤ)) := by
      refine ⟨(k : ℤ), ?_⟩
      push_cast
      ring
    have hp_dvd_sub : (p : ℤ) ∣ f.eval ((N₀ + k * p : ℕ) : ℤ) - f.eval (N₀ : ℤ) :=
      hp_dvd_diff.trans hsub_dvd
    have hp_dvd_fk : (p : ℤ) ∣ f.eval ((N₀ + k * p : ℕ) : ℤ) := by
      have := dvd_add hp_dvd_sub hp_dvd_f0
      simpa using this
    have hp_dvd_nat : p ∣ (f.eval ((N₀ + k * p : ℕ) : ℤ)).natAbs := by
      exact Int.natCast_dvd.mp hp_dvd_fk
    have hpk_prime : (f.eval ((N₀ + k * p : ℕ) : ℤ)).natAbs.Prime :=
      hall (N₀ + k * p) (Nat.le_add_right N₀ (k * p))
    have habs_eq : (f.eval ((N₀ + k * p : ℕ) : ℤ)).natAbs = p :=
      ((Nat.dvd_prime hpk_prime).mp hp_dvd_nat).resolve_left hp.ne_one |>.symm
    rcases Int.natAbs_eq (f.eval ((N₀ + k * p : ℕ) : ℤ)) with hpos | hneg
    · left; rw [hpos, habs_eq]
    · right; rw [hneg, habs_eq]
  -- Construct the non-zero polynomial `g = (f - C p) * (f + C p)`.
  let g : ℤ[X] := (f - Polynomial.C (p : ℤ)) * (f + Polynomial.C (p : ℤ))
  have hf_ne_C : ∀ c : ℤ, f ≠ Polynomial.C c := by
    intro c heq
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_C] at this
    omega
  have hg_ne_zero : g ≠ 0 := by
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (hf_ne_C (p : ℤ))
    · intro h
      apply hf_ne_C (-(p : ℤ))
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h
  -- Exhibit `g.natDegree + 1` distinct roots of `g`, contradicting `g.roots.card ≤ g.natDegree`.
  let S : Finset ℤ := (Finset.range (g.natDegree + 1)).image (fun k => ((N₀ + k * p : ℕ) : ℤ))
  have hS_card : S.card = g.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro k₁ k₂ heq
      have hnat : N₀ + k₁ * p = N₀ + k₂ * p := Int.ofNat.inj heq
      exact Nat.eq_of_mul_eq_mul_right hp_pos (Nat.add_left_cancel hnat)
  have hS_sub : S.val ⊆ g.roots := by
    intro x hx
    have hx' : x ∈ S := hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
    rw [Polynomial.mem_roots hg_ne_zero, Polynomial.IsRoot.def]
    simp only [g, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    rcases hval_eq k with h1 | h2
    · rw [h1]; ring
    · rw [h2]; ring
  have hle : S.card ≤ g.roots.card := by
    have hnd : S.val.Nodup := S.nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hS_sub)
  have hroots : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega

/-! ## Part 3: Exponential Explosion of Stacked Wheel-30 Waves -/

/-- The stacked period `Λ(B) = ∏_{7 ≤ q ≤ B, q prime} q` of all Wheel-30 exclusion waves
up to cutoff `B`. -/
def wavePeriod30 (B : ℕ) : ℕ :=
  ∏ q ∈ (Nat.primesLE B).filter (fun q => 5 < q), q

theorem thirty_mul_wavePeriod30 {B : ℕ} (hB : 5 ≤ B) :
    30 * wavePeriod30 B = primorial B := by
  rw [primorial_eq_prod_primesLE, wavePeriod30]
  have hsmall : (Nat.primesLE B).filter (fun q => ¬5 < q) = {2, 3, 5} := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hq⟩, hle⟩
      have hq5 : q ≤ 5 := by omega
      have hq2 : 2 ≤ q := hq.two_le
      have : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hq (by decide)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
      · exact ⟨⟨by omega, Nat.prime_three⟩, by omega⟩
      · exact ⟨⟨by omega, Nat.prime_five⟩, by omega⟩
  have hprod_small : ∏ q ∈ (Nat.primesLE B).filter (fun q => ¬5 < q), q = 30 := by
    rw [hsmall]
    decide
  rw [← hprod_small, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not (Nat.primesLE B) (fun q => 5 < q) id

/-- **Combinatorial Explosion of Stacked Waves**: `log (Λ(B)) ~ B` as `B → ∞`, proving that
the combined Wheel-30 wave period grows exponentially like `e^B = e^(√N)`. -/
theorem log_wavePeriod30_asymptotic :
    (fun B : ℕ ↦ Real.log (wavePeriod30 B)) ~[atTop] (fun B : ℕ ↦ (B : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hprim := Nat.tendsto_log_primorial_div_atTop
    have hconst : Tendsto (fun B : ℕ ↦ Real.log (30 : ℝ) / (B : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log 30)
    have hdiff : Tendsto (fun B : ℕ ↦ Real.log (primorial B) / (B : ℝ) - Real.log 30 / (B : ℝ))
        atTop (𝓝 (1 - 0)) := hprim.sub hconst
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 5] with B hB
    have h30 : (30 : ℝ) ≠ 0 := by norm_num
    have hwp_pos : 0 < wavePeriod30 B := by
      unfold wavePeriod30
      exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos
    have hwp_ne : (wavePeriod30 B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hwp_pos.ne'
    have heq : (primorial B : ℝ) = (30 : ℝ) * (wavePeriod30 B : ℝ) := by
      exact_mod_cast (thirty_mul_wavePeriod30 hB).symm
    rw [heq, Real.log_mul h30 hwp_ne]
    simp only [Pi.div_apply]
    ring
  · filter_upwards [eventually_ge_atTop 1] with B hB
    exact Nat.cast_ne_zero.mpr (by omega)

/-- The combined Wheel-30 wave period `Λ(B)` eventually exceeds the entire valid range `B²`
for which wave cutoff `B = √N` applies. -/
theorem wavePeriod30_eventually_gt_sq :
    ∀ᶠ B : ℕ in atTop, B ^ 2 < wavePeriod30 B := by
  -- From `log(Λ(B)) / B → 1`, eventually `log(Λ(B)) ≥ B / 2`.
  have hlim : Tendsto (fun B : ℕ ↦ Real.log (wavePeriod30 B) / (B : ℝ)) atTop (𝓝 1) := by
    have := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_ge_atTop 1] with B hB
      exact Nat.cast_ne_zero.mpr (by omega))).mp log_wavePeriod30_asymptotic
    exact this
  have hhalf : ∀ᶠ B : ℕ in atTop, (1 / 2 : ℝ) < Real.log (wavePeriod30 B) / (B : ℝ) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  -- Also `2 * log B / B → 0`, so eventually `2 * log B < B / 2`.
  have hlog : Tendsto (fun B : ℕ ↦ (2 : ℝ) * Real.log (B : ℝ) / (B : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    simpa [mul_div_assoc] using h2
  have hlog_lt : ∀ᶠ B : ℕ in atTop, (2 : ℝ) * Real.log (B : ℝ) / (B : ℝ) < 1 / 2 :=
    hlog.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hhalf, hlog_lt, eventually_ge_atTop 2] with B hB1 hB2 hBge
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwp_pos : 0 < wavePeriod30 B := by
    unfold wavePeriod30
    exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos
  have h1 : (2 : ℝ) * Real.log (B : ℝ) < Real.log (wavePeriod30 B) := by
    have ha : (2 : ℝ) * Real.log (B : ℝ) < (1 / 2 : ℝ) * (B : ℝ) :=
      (div_lt_iff₀ hBpos).mp hB2
    have hb : (1 / 2 : ℝ) * (B : ℝ) < Real.log (wavePeriod30 B) :=
      (lt_div_iff₀ hBpos).mp hB1
    linarith
  have hsq : Real.log ((B ^ 2 : ℕ) : ℝ) < Real.log (wavePeriod30 B) := by
    rw [Nat.cast_pow, Real.log_pow]
    simpa using h1
  have hlt_real : ((B ^ 2 : ℕ) : ℝ) < (wavePeriod30 B : ℝ) :=
    (Real.log_lt_log_iff (by positivity) (Nat.cast_pos.mpr hwp_pos)).mp hsq
  exact_mod_cast hlt_real

end Primorial
