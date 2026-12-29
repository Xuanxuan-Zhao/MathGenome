import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CosineSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.IntervalPoly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

noncomputable section
namespace JointExpansions.AN13
open Periodic Polynomial Polynomial.Chebyshev
open scoped ComplexConjugate

theorem cosMode_coe (k : ℕ) (t : ℝ) :
    cosMode k (t : AngleCircle) = Real.cos (k * t) := by
  change (mode k (t : AngleCircle)).re = _
  rw [mode_coe, show Complex.I * (↑(k : ℤ) : ℂ) * t =
    ↑((k : ℝ) * t) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

theorem cosineAngle (t : ℝ) : (cosPoint (t : AngleCircle)).val = Real.cos t := by
  change cosMode 1 (t : AngleCircle) = _
  simp [cosMode_coe]

private def sectionCos : C(CosInterval, AngleCircle) :=
  ⟨fun x => ↑(Real.arccos x.val), by fun_prop⟩

private theorem cos_section (x : CosInterval) : cosPoint (sectionCos x) = x :=
  Subtype.ext ((cosineAngle _).trans (Real.cos_arccos x.property.1 x.property.2))

variable (𝕂 : Type*) [RCLike 𝕂]

theorem cosineIsometry : Isometry (cosineLift 𝕂) := by
  have h (f : C(CosInterval, 𝕂)) : ‖cosineLift 𝕂 f‖ = ‖f‖ := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => f.norm_coe_le_norm (cosPoint x)
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
      simpa only [cosineLift, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.comp_apply,
        cos_section] using (cosineLift 𝕂 f).norm_coe_le_norm (sectionCos x)
  exact Isometry.of_dist_eq fun f g => by rw [dist_eq_norm, ← map_sub, h, dist_eq_norm]

private theorem mode_flip (k : ℤ) (x : AngleCircle) : mode k (-x) = conj (mode k x) := by
  rw [← fourier_neg]
  change fourier k (-x) = fourier (-k) x
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

theorem cosineRange : LinearMap.range (cosineLift 𝕂) = evenSpace 𝕂 := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩ x
    change g (cosPoint (-x)) = g (cosPoint x)
    apply congrArg g
    apply Subtype.ext
    change (mode 1 (-x)).re = (mode 1 x).re
    rw [mode_flip, Complex.conj_re]
  · intro hf
    refine ⟨f.comp sectionCos, ?_⟩
    ext x
    induction x using QuotientAddGroup.induction_on with
    | _ t =>
      change f ((Real.arccos (cosPoint (t : AngleCircle)).val : ℝ) : AngleCircle) = f (t : AngleCircle)
      rw [cosineAngle]
      obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp
        (Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)).symm
      have hz : ((2 * k * Real.pi : ℝ) : AngleCircle) = 0 := by
        rw [show 2 * k * Real.pi = k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring,
          AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
      rcases hk with h | h
      · rw [h, AddCircle.coe_add, hz, zero_add]
      · rw [h, AddCircle.coe_sub, hz, zero_sub]
        exact hf _

theorem cosineChebyshev (k : ℕ) : (T 𝕂 k).degree = k ∧
    cosineLift 𝕂 (intervalRestrict 𝕂 (-1) 1 (T 𝕂 k)) = cosineWave 𝕂 k := by
  refine ⟨by simp [degree_T], ?_⟩
  ext x
  induction x using QuotientAddGroup.induction_on with
  | _ t =>
    change (T 𝕂 k).eval (↑(cosPoint (t : AngleCircle)).val) =
      (cosMode k (t : AngleCircle) : 𝕂)
    rw [cosineAngle, cosMode_coe, ← map_T (algebraMap ℝ 𝕂)]
    change eval (algebraMap ℝ 𝕂 (Real.cos t)) _ = _
    rw [eval_map_apply, T_real_cos, Int.cast_natCast]

theorem cosineSpan (n : ℕ) :
    (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) =
      Submodule.span 𝕂 (cosineWave 𝕂 '' Set.Iic n) := by
  let S := chebyshevTSequence 𝕂
  have hs : ∀ i ≤ n, IsUnit (S i).leadingCoeff :=
    fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))
  rw [intervalPoly, ← S.span_degreeLE hs, Submodule.map_span, Submodule.map_span,
    Set.image_image, Set.image_image]
  exact congrArg (fun g : ℕ → C(AngleCircle, 𝕂) => Submodule.span 𝕂 (g '' Set.Iic n))
    (funext fun k => (cosineChebyshev 𝕂 k).2)

private def reflection : C(AngleCircle, AngleCircle) := ⟨fun x => -x, continuous_neg⟩

private theorem even_span_le {s : Set C(AngleCircle, 𝕂)} {V : Submodule 𝕂 C(AngleCircle, 𝕂)}
    (h : ∀ g ∈ s, g + g.comp reflection ∈ V) :
    Submodule.span 𝕂 s ⊓ evenSpace 𝕂 ≤ V := by
  rintro f ⟨hf, he⟩
  have H : f + f.comp reflection ∈ V := by
    clear he
    induction hf using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => exact V.add_mem V.zero_mem V.zero_mem
    | add a b _ _ ha hb =>
      change a + b + (a.comp reflection + b.comp reflection) ∈ V
      rw [add_add_add_comm]
      exact V.add_mem ha hb
    | smul c a _ ha =>
      change c • a + c • a.comp reflection ∈ V
      rw [← smul_add]
      exact V.smul_mem c ha
  have heq : f.comp reflection = f := ContinuousMap.ext fun x => he x
  rw [heq, ← two_smul 𝕂 f] at H
  simpa using V.smul_mem (2 : 𝕂)⁻¹ H

private theorem wave_even (n : ℕ) :
    (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) ≤ evenSpace 𝕂 := by
  rw [← cosineRange]
  exact LinearMap.map_le_range

theorem cosineReal (n : ℕ) :
    (intervalPoly ℝ (-1) 1 n).map (cosineLift ℝ) =
    realTrigDegree n ⊓ evenSpace ℝ := by
  apply le_antisymm
  · refine le_inf ?_ (wave_even ℝ n)
    rw [cosineSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change cosMode k ∈ realTrigDegree n
    apply Submodule.subset_span
    by_cases h : k = 0
    · left
      subst k
      ext x
      change (fourier 0 x).re = (1 : ℝ)
      rw [fourier_zero, Complex.one_re]
    · exact Or.inr (Or.inl ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr h, hk⟩, rfl⟩)
  · rw [cosineSpan]
    apply even_span_le ℝ
    rintro _ (rfl | (⟨k, hk, rfl⟩ | ⟨k, _, rfl⟩))
    · have h : (1 : C(AngleCircle, ℝ)) = cosineWave ℝ 0 := by
        ext x
        change (1 : ℝ) = (fourier 0 x).re
        rw [fourier_zero, Complex.one_re]
      have hm := Submodule.subset_span (R := ℝ)
        (s := cosineWave ℝ '' Set.Iic n) ⟨0, Nat.zero_le n, h.symm⟩
      exact Submodule.add_mem _ hm hm
    · have hm : cosMode k ∈ Submodule.span ℝ (cosineWave ℝ '' Set.Iic n) :=
        Submodule.subset_span ⟨k, hk.2, rfl⟩
      have he : (cosMode k).comp reflection = cosMode k := by
        ext x
        change (mode k (-x)).re = (mode k x).re
        rw [mode_flip, Complex.conj_re]
      rw [he]
      exact Submodule.add_mem _ hm hm
    · have he : sinMode k + (sinMode k).comp reflection = 0 := by
        ext x
        change (mode k x).im + (mode k (-x)).im = 0
        rw [mode_flip, Complex.conj_im, add_neg_cancel]
      rw [he]
      exact Submodule.zero_mem _

private theorem pair_modes (k : ℤ) :
    mode k + mode (-k) = (2 : ℂ) • cosineWave ℂ k.natAbs := by
  apply ContinuousMap.ext
  intro x
  change fourier k x + fourier (-k) x = (2 : ℂ) * ↑(fourier (k.natAbs : ℤ) x).re
  have h : (fourier (k.natAbs : ℤ) x).re = (fourier k x).re := by
    rcases le_total 0 k with hk | hk
    · rw [Int.natAbs_of_nonneg hk]
    · rw [Int.ofNat_natAbs_of_nonpos hk, fourier_neg, Complex.conj_re]
  rw [h, fourier_neg]
  apply Complex.ext <;> simp <;> ring

theorem cosineComplex (n : ℕ) :
    (intervalPoly ℂ (-1) 1 n).map (cosineLift ℂ) =
    complexTrigDegree n ⊓ evenSpace ℂ := by
  apply le_antisymm
  · refine le_inf ?_ (wave_even ℂ n)
    rw [cosineSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change k ≤ n at hk
    have hm (j : ℤ) (hj : -(n : ℤ) ≤ j) (hj' : j ≤ n) : mode j ∈ complexTrigDegree n :=
      Submodule.subset_span ⟨j, ⟨hj, hj'⟩, rfl⟩
    have H := (complexTrigDegree n).add_mem (hm k (by omega) (by omega))
      (hm (-k) (by omega) (by omega))
    rw [pair_modes] at H
    simpa using (complexTrigDegree n).smul_mem (2 : ℂ)⁻¹ H
  · rw [cosineSpan]
    apply even_span_le ℂ
    rintro _ ⟨k, ⟨hl, hu⟩, rfl⟩
    have hf : (mode k).comp reflection = mode (-k) := by
      apply ContinuousMap.ext
      intro x
      exact (mode_flip k x).trans fourier_neg.symm
    rw [hf, pair_modes]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨k.natAbs, show k.natAbs ≤ n by omega, rfl⟩

end JointExpansions.AN13
