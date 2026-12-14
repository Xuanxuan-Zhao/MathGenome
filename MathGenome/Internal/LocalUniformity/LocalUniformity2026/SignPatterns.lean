import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SignPatterns
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LogChowla
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Loglaw
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LogChowla
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort

open scoped BigOperators
open Finset
open LocalUniformity.LoglawSpec (harmonicExpectation)

namespace LocalUniformity.SignPatterns

noncomputable section

private theorem pattern_indicator {J : ℕ} (σ : Fin J → ℂ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (n : ℕ) :
    (if ∀ j, liouville (n + (j.val + 1)) = σ j then (1 : ℂ) else 0) =
      ((2 : ℂ) ^ J)⁻¹ * ∏ j : Fin J, (1 + σ j * liouville (n + (j.val + 1))) := by
  classical
  by_cases h : ∀ j, liouville (n + (j.val + 1)) = σ j
  · rw [ite_eq_left h]
    have hfactor (j : Fin J) : 1 + σ j * liouville (n + (j.val + 1)) = 2 := by
      rw [h j]
      rcases hσ j with hj | hj <;> rw [hj] <;> norm_num
    simp only [hfactor, prod_const, card_univ, Fintype.card_fin]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (by norm_num) : (2 : ℂ) ^ J ≠ 0)]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hfactor : 1 + σ j * liouville (n + (j.val + 1)) = 0 := by
      have hl : liouville (n + (j.val + 1)) = 1 ∨
          liouville (n + (j.val + 1)) = -1 := by
        rw [LocalUniformity.liouville_eq_parity _ (by omega)]
        exact neg_one_pow_eq_or _ _
      rcases hσ j with hs | hs <;> rcases hl with hl | hl <;>
        simp_all
    rw [ite_eq_right (fun hall => hj (hall j)), prod_eq_zero (mem_univ j) hfactor, mul_zero]

private theorem harmonicExpectation_sum {ι : Type*} (s : Finset ι)
    (X ω : ℝ) (u : ι → ArithmeticSequence) :
    harmonicExpectation X ω (fun n => ∑ i ∈ s, u i n) =
      ∑ i ∈ s, harmonicExpectation X ω (u i) := by
  unfold harmonicExpectation
  simp_rw [div_eq_mul_inv, sum_mul]
  rw [sum_comm]

private theorem harmonicExpectation_const {X ω : ℝ} (h : LogAdmissible X ω)
    (c : ℂ) : harmonicExpectation X ω (fun _ => c) = c := by
  have hm : (LoglawSpec.harmonicMass X ω : ℂ) ≠ 0 := by
    exact_mod_cast (Loglaw.probability X ω h).1.ne'
  unfold harmonicExpectation
  simp only [div_eq_mul_inv, ← mul_sum]
  have hcast : (∑ n ∈ logWindow X ω, (n : ℂ)⁻¹) = (LoglawSpec.harmonicMass X ω : ℂ) := by
    simp [LoglawSpec.harmonicMass]
  rw [hcast, mul_assoc, mul_inv_cancel₀ hm, mul_one]

private theorem harmonic_cancellation (u : ArithmeticSequence)
    (hu : UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖logAverage x.1 x.2 u‖)) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖harmonicExpectation x.1 x.2 u‖) := by
  obtain ⟨C, hC, hmass⟩ := Loglaw.massEstimate
  intro ε hε
  obtain ⟨M, hM⟩ := hu (ε / 2) (by positivity)
  refine ⟨max M (Real.exp (2 * C + 1)), ?_⟩
  rintro ⟨X, ω⟩ h hx
  have hw : 0 < ω := lt_of_lt_of_le (by norm_num) h.1
  have hl : 0 < Real.log ω := Real.log_pos (lt_of_lt_of_le (by norm_num) h.1)
  have hm := (Loglaw.probability X ω h).1
  have hlarge := (Real.le_log_iff_exp_le hw).2 ((le_max_right _ _).trans hx)
  have hratio : Real.log ω / LoglawSpec.harmonicMass X ω ≤ 2 :=
    (div_le_iff₀ hm).2 (by linarith [(abs_le.mp (hmass X ω h)).1])
  have hsmall := hM (X, ω) h ((le_max_left _ _).trans hx)
  rw [abs_of_nonneg (norm_nonneg _)] at hsmall ⊢
  have heq : harmonicExpectation X ω u =
      logAverage X ω u * ((Real.log ω : ℂ) / (LoglawSpec.harmonicMass X ω : ℂ)) := by
    unfold harmonicExpectation logAverage
    have hlog : (Real.log ω : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hmass' : (LoglawSpec.harmonicMass X ω : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  change ‖harmonicExpectation X ω u‖ < ε
  rw [heq, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hm]
  calc
    _ ≤ ‖logAverage X ω u‖ * 2 := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ < ε := by linarith

private theorem subset_cancellation (chowla : LogChowlaSpec.chowlaStatement)
    {J : ℕ} (s : Finset (Fin J)) (hs : s.Nonempty) (c : ℂ) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖harmonicExpectation x.1 x.2
        (fun n => c * ∏ j ∈ s, liouville (n + (j.val + 1)))‖) := by
  let k := s.card - 1
  let e := (s.orderIsoOfFin (show s.card = k + 1 by
    have := hs.card_pos
    omega)).toEquiv
  let b : Fin (k + 1) → ℕ := fun i => (e i).val.val + 1
  have hb : Function.Injective b := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_right_cancel hij
  have hweight : BoundedPeriodic (fun _ => c) :=
    ⟨⟨‖c‖, norm_nonneg _, fun _ _ => le_rfl⟩, ⟨1, Nat.one_pos, fun _ _ => rfl⟩⟩
  have hc := chowla k (fun _ => 1) b (fun _ => 1) (fun _ => Nat.one_pos)
    (fun i j hij => by simpa using fun he : b j = b i => hij (hb he).symm)
    (fun _ => Nat.one_pos) ⟨0, odd_one⟩ (fun _ => liouville)
    (fun _ => Or.inl rfl) (fun _ => c) hweight
  have heq (n : ℕ) :
      (∏ i, liouville (1 * n + b i) ^ 1) =
        ∏ j ∈ s, liouville (n + (j.val + 1)) := by
    simp only [one_mul, pow_one]
    rw [← prod_coe_sort s (fun j : Fin J => liouville (n + (j.val + 1)))]
    exact Fintype.prod_equiv e _ _ (fun _ => rfl)
  exact harmonic_cancellation _ (by simpa only [heq] using hc)

private theorem finite_sum_cancellation {ι : Type*} (s : Finset ι)
    (u : ι → ℝ × ℝ → ℂ)
    (hu : ∀ i ∈ s, UniformlyVanishesOn
      (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd (fun x => ‖u i x‖)) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd
      (fun x => ‖∑ i ∈ s, u i x‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨0, fun x hx hcut => ?_⟩
    simpa using hε
  | insert i s hi ih =>
    intro ε hε
    obtain ⟨M₁, h₁⟩ := hu i (mem_insert_self i s) (ε / 2) (by positivity)
    obtain ⟨M₂, h₂⟩ := ih (fun j hj => hu j (mem_insert_of_mem hj)) (ε / 2)
      (by positivity)
    refine ⟨max M₁ M₂, fun x hx hM => ?_⟩
    have h₁x := h₁ x hx ((le_max_left _ _).trans hM)
    have h₂x := h₂ x hx ((le_max_right _ _).trans hM)
    simp only [abs_of_nonneg (norm_nonneg _), sum_insert hi] at h₁x h₂x ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)

theorem signPatterns_conditional (chowla : LogChowlaSpec.chowlaStatement) :
    SignPatternsSpec.signPatternsStatement := by
  classical
  intro J _ σ hσ
  let c : ℂ := ((2 : ℂ) ^ J)⁻¹
  let terms (s : Finset (Fin J)) : ArithmeticSequence :=
    fun n => (c * ∏ j ∈ s, σ j) * ∏ j ∈ s, liouville (n + (j.val + 1))
  let subsets := (univ : Finset (Fin J)).powerset
  have hExpand (n : ℕ) :
      (if ∀ j, liouville (n + (j.val + 1)) = σ j then (1 : ℂ) else 0) =
        ∑ s ∈ subsets, terms s n := by
    rw [pattern_indicator σ hσ n, prod_one_add, mul_sum]
    simp only [terms, subsets, c, ← mul_assoc, prod_mul_distrib]
  have hEmpty : (∅ : Finset (Fin J)) ∈ subsets := by simp [subsets]
  have hSum := finite_sum_cancellation (subsets.erase ∅)
    (fun s x => harmonicExpectation x.1 x.2 (terms s)) (fun s hs =>
      subset_cancellation chowla s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1) _)
  intro ε hε
  obtain ⟨M, hM⟩ := hSum ε hε
  refine ⟨M, ?_⟩
  rintro ⟨X, ω⟩ hx hcut
  have heq := sum_erase_add (f := fun s => harmonicExpectation X ω (terms s)) _ hEmpty
  have hConst : harmonicExpectation X ω (terms ∅) = c := by
    simpa only [terms, prod_empty, mul_one] using harmonicExpectation_const hx c
  rw [hConst] at heq
  simp only [hExpand, harmonicExpectation_sum, ← heq, show ((2 : ℂ) ^ J)⁻¹ = c from rfl,
    add_sub_cancel_right]
  exact hM (X, ω) hx hcut

end

end LocalUniformity.SignPatterns

theorem _root_.«LocalUniformity».«SignPatterns».«signPatterns» : _root_.«LocalUniformity».«SignPatternsSpec».«signPatternsStatement» :=
  @_root_.«LocalUniformity».«SignPatterns».«signPatterns_conditional» (@_root_.«LocalUniformity».«LogChowla».«chowla»)
