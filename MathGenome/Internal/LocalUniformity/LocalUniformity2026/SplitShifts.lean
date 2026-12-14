import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SplitShifts
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ShiftSeries
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ShiftSeries
namespace LocalUniformity.SplitShifts

open Polynomial
open scoped BigOperators

private theorem norm_sum_roots_le (s : Multiset ℂ) (R : ℝ)
    (h : ∀ z ∈ s, ‖z‖ ≤ R) : ‖s.sum‖ ≤ (s.card : ℝ) * R := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc
      ‖z + s.sum‖ ≤ ‖z‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ R + (s.card : ℝ) * R :=
        add_le_add (h z (by simp)) (ih fun w hw => h w (by simp [hw]))
      _ = _ := add_comm _ _

private theorem coeff_one_le_of_zeroFree (P : ℂ[X]) {R : ℝ} (hR : 0 < R)
    (hP : P.eval 0 = 1) (hz : ∀ z : ℂ, ‖z‖ < R⁻¹ → P.eval z ≠ 0) :
    ‖P.coeff 1‖ ≤ (P.natDegree : ℝ) * R := by
  have h₀ : P.coeff 0 = 1 := (coeff_zero_eq_eval_zero P).trans hP
  have ht : P.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (h₀ ▸ one_ne_zero))
  have hd : P.reverse.natDegree = P.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  have hm : P.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff, ht, h₀]
  have hc : P.reverse.nextCoeff = P.coeff 1 := by
    by_cases h : P.natDegree = 0
    · rw [nextCoeff, hd, ite_eq_left h, coeff_eq_zero_of_natDegree_lt (by simp [h])]
    · have hp : 0 < P.natDegree := Nat.pos_of_ne_zero h
      rw [nextCoeff_of_natDegree_pos (hd ▸ hp), hd, coeff_reverse, revAt_le (Nat.sub_le _ _)]
      congr 1
      omega
  have hs : P.reverse.Splits := IsAlgClosed.splits _
  have hr : ∀ z ∈ P.reverse.roots, ‖z‖ ≤ R := by
    intro z hzmem
    by_contra! hlarge
    have hznorm : 0 < ‖z‖ := hR.trans hlarge
    have hz₀ : z ≠ 0 := norm_pos_iff.mp hznorm
    let := invertibleOfNonzero (inv_ne_zero hz₀)
    have hroot : P.reverse.eval z = 0 := isRoot_of_mem_roots hzmem
    have hinv : P.eval z⁻¹ = 0 := by
      have he := eval₂_reverse_eq_zero_iff (RingHom.id ℂ) z⁻¹ P
      simpa only [eval₂_id, invOf_eq_inv, inv_inv] using he.mp (by
        simpa only [eval₂_id, invOf_eq_inv, inv_inv] using hroot)
    apply hz z⁻¹ _ hinv
    rw [norm_inv]
    exact (inv_lt_inv₀ hznorm hR).mpr hlarge
  rw [← hc, hs.nextCoeff_eq_neg_sum_roots_of_monic hm, norm_neg]
  simpa only [← hs.natDegree_eq_card_roots, hd] using norm_sum_roots_le _ R hr

private theorem mem_monicPolynomials {p : ℕ} [Fact p.Prime] (d : ℕ)
    (F : (ZMod p)[X]) :
    F ∈ ShiftSeriesSpec.monicPolynomials p d ↔ F.Monic ∧ F.natDegree = d := by
  classical
  simp [ShiftSeriesSpec.monicPolynomials]

private theorem degreeSum_one {p v : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (a : Fin v → ZMod p) (positive : Fin v → Bool) :
    ShiftSeriesSpec.degreeSum χ a positive 1 =
      ∑ x : ZMod p, ∏ i : Fin v, (if positive i then χ else χ⁻¹) (a i - x) := by
  classical
  let linear : ZMod p ↪ (ZMod p)[X] :=
    ⟨fun x => X - C x, fun x y h => by
      simpa using congrArg (fun F : (ZMod p)[X] => F.coeff 0) h⟩
  have hmonic : ShiftSeriesSpec.monicPolynomials p 1 = Finset.univ.map linear := by
    ext F
    rw [mem_monicPolynomials, Finset.mem_map]
    constructor
    · rintro ⟨hm, hd⟩
      refine ⟨-F.coeff 0, Finset.mem_univ _, ?_⟩
      change X - C (-F.coeff 0) = F
      rw [C_neg, sub_neg_eq_add, ← hm.eq_X_add_C hd]
    · rintro ⟨x, _, rfl⟩
      exact ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩
  rw [ShiftSeriesSpec.degreeSum, hmonic, Finset.sum_map]
  change (∑ x : ZMod p, ∏ i : Fin v,
      (if positive i then χ else χ⁻¹) ((X - C x).eval (a i))) = _
  simp

private theorem norm_sum_sub_eq {p v : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (a : Fin v → ZMod p) (positive : Fin v → Bool) :
    ‖∑ x : ZMod p, ∏ i : Fin v, (if positive i then χ else χ⁻¹) (x - a i)‖ =
      ‖∑ x : ZMod p, ∏ i : Fin v, (if positive i then χ else χ⁻¹) (a i - x)‖ := by
  let ψ (i : Fin v) : DirichletCharacter ℂ p := if positive i then χ else χ⁻¹
  change ‖∑ x : ZMod p, ∏ i, ψ i (x - a i)‖ = ‖∑ x : ZMod p, ∏ i, ψ i (a i - x)‖
  have he (x : ZMod p) :
      (∏ i, ψ i (x - a i)) = (∏ i, ψ i (-1)) * (∏ i, ψ i (a i - x)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← map_mul, neg_one_mul, neg_sub]
  have hu : IsUnit (-1 : ZMod p) := isUnit_one.neg
  have hn (i : Fin v) : ‖ψ i (-1)‖ = 1 := by
    rw [← hu.unit_spec]
    exact (ψ i).unit_norm_eq_one hu.unit
  rw [Finset.sum_congr rfl (fun x _ => he x), ← Finset.mul_sum, norm_mul, norm_prod]
  simp [hn]

/-- The split-shift estimate from the polynomial identity and its zero-free disk. -/
theorem splitShifts_conditional
    (hpoly : ShiftSeriesSpec.polynomialStatement)
    (hzero : ShiftSeriesSpec.zeroFreeStatement) : SplitShiftsSpec.statement := by
  intro p v _ hv χ hχ a ha positive
  classical
  obtain ⟨hseries, hd, hconstant⟩ := hpoly p v hv χ hχ a ha positive
  have hfirst : (ShiftSeriesSpec.L χ a positive).coeff 1 =
      ShiftSeriesSpec.degreeSum χ a positive 1 := by
    simpa only [Polynomial.coeff_coe, ShiftSeriesSpec.series, PowerSeries.coeff_mk] using
      congrArg (fun S : PowerSeries ℂ => PowerSeries.coeff 1 S) hseries
  have hR : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  rw [norm_sum_sub_eq χ a positive, ← degreeSum_one, ← hfirst]
  exact (coeff_one_le_of_zeroFree _ hR hconstant (hzero p v hv χ hχ a ha positive)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hR.le)

end LocalUniformity.SplitShifts

theorem _root_.«LocalUniformity».«SplitShifts».«splitShifts» : _root_.«LocalUniformity».«SplitShiftsSpec».«statement» :=
  @_root_.«LocalUniformity».«SplitShifts».«splitShifts_conditional» (@_root_.«LocalUniformity».«ShiftSeries».«polynomial») (@_root_.«LocalUniformity».«ShiftSeries».«zeroFree»)
