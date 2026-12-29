import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTResolventDerivatives
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped RealInnerProductSpace NNReal
namespace A056.OTPotential

variable {d : ℕ}

private theorem ae_diff {S : E d → E d} {K : ℝ≥0} (h : LipschitzWith K S) :
    ∀ᵐ z ∂volume, _root_.DifferentiableAt ℝ S z := by
  simpa only [Measure.restrict_univ] using
    (rademacherPart (f := S) isOpen_univ (fun _ _ =>
      ⟨K, Set.univ, Filter.univ_mem, h.lipschitzOnWith⟩)).1

private theorem positive_derivative {S T : E d → E d} {f : E d → EReal}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : ∀ p, HasGradientAt f (S p) p)
    (hl : LipschitzWith (Real.toNNReal (1 / b)) T)
    {z : E d} (hs : _root_.DifferentiableAt ℝ S z)
    (hi : a • fderiv ℝ S z + b • fderiv ℝ T z = ContinuousLinearMap.id ℝ (E d)) :
    (fderiv ℝ S z).IsPositive := by
  refine ⟨?_, ?_⟩
  · let R : E d →L[ℝ] E d →L[ℝ] ℝ := innerSL ℝ
    have hR (p : E d) : HasFDerivAt (realPart f) ((R ∘ S) p) p :=
      (hg p).2.hasFDerivAt
    intro v w
    change ⟪fderiv ℝ S z v, w⟫ = ⟪v, fderiv ℝ S z w⟫
    rw [real_inner_comm _ v]
    exact second_derivative_symmetric hR (R.hasFDerivAt.comp z hs.hasFDerivAt) v w
  intro v
  change 0 ≤ ⟪fderiv ℝ S z v, v⟫
  have hn : ‖fderiv ℝ T z‖ ≤ 1 / b := by
    simpa only [Real.coe_toNNReal _ (one_div_pos.mpr hb).le] using
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := z) hl)
  have hc : ‖b • fderiv ℝ T z v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    calc
      _ ≤ b * ((1 / b) * ‖v‖) := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hn (norm_nonneg v))) hb.le
      _ = _ := by rw [← mul_assoc, mul_one_div_cancel hb.ne', one_mul]
  have he : a • fderiv ℝ S z v + b • fderiv ℝ T z v = v :=
    DFunLike.congr_fun hi v
  have h := congrArg (fun w => ⟪w, v⟫) he
  change ⟪_ + _, v⟫ = ⟪v, v⟫ at h
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hle := (real_inner_le_norm (b • fderiv ℝ T z v) v).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg v))
  exact nonneg_of_mul_nonneg_right (by linarith only [h, hle] : 0 ≤ a * ⟪fderiv ℝ S z v, v⟫) ha

theorem resolventDerivatives :
  ∀ {d : ℕ} {t : ℝ}, 0 < t → t < 1 →
    ∀ {u : E d → EReal} {S T : E d → E d},
    (∀ z, (1-t) • S z + t • T z = z) →
    (∀ z, HasGradientAt (conjugate (quadraticPotential (1-t) t u)) (S z) z) →
    (∀ z, HasGradientAt (conjugate (quadraticPotential t (1-t) (conjugate u))) (T z) z) →
    LipschitzWith (Real.toNNReal (1 / (1-t))) S →
    LipschitzWith (Real.toNNReal (1 / t)) T →
    ∀ᵐ z ∂volume, _root_.DifferentiableAt ℝ S z ∧ _root_.DifferentiableAt ℝ T z ∧
      (fderiv ℝ S z).IsPositive ∧ (fderiv ℝ T z).IsPositive ∧
      (1-t) • fderiv ℝ S z + t • fderiv ℝ T z = ContinuousLinearMap.id ℝ (E d)
    := by
  intro d t ht ht' u S T hi gs gt ls lt
  filter_upwards [ae_diff ls, ae_diff lt] with z hs htD
  have h := (hs.hasFDerivAt.const_smul (1-t)).add (htD.hasFDerivAt.const_smul t)
  rw [show ((1-t) • S + t • T) = id from funext hi] at h
  have e := h.unique (hasFDerivAt_id z)
  exact ⟨hs, htD, positive_derivative (sub_pos.mpr ht') ht gs lt hs e,
    positive_derivative ht (sub_pos.mpr ht') gt ls htD ((add_comm _ _).trans e), e⟩

end A056.OTPotential
