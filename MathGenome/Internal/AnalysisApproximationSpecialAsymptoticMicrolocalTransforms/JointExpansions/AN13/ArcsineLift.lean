import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ArcsineLift
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CosineSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.PeriodicError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

noncomputable section
namespace JointExpansions.AN13
open Periodic MeasureTheory Set Real Polynomial.Chebyshev
open scoped ENNReal

theorem arcsineDensity :
    arcsineMeasure.map (Subtype.val : CosInterval → ℝ) =
    (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1 - x ^ 2)))) := by
  have : IsFiniteMeasure measureT :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (integrable_measureT continuousOn_const)
  have : IsFiniteMeasure (ENNReal.ofReal π⁻¹ • measureT) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  trans ENNReal.ofReal π⁻¹ • measureT
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [arcsineMeasure, Measure.map_map measurable_subtype_coe cosPoint.continuous.measurable,
      integral_map (measurable_subtype_coe.comp cosPoint.continuous.measurable).aemeasurable
        f.continuous.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), integral_measureT_eq_integral_cos]
    change (∫ x : AngleCircle, f (cosPoint x).val ∂AddCircle.haarAddCircle) = _
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-π),
      show -π + 2 * π = π by ring]
    simp_rw [cosineAngle]
    have hc : Continuous (fun t => f (cos t)) := f.continuous.comp continuous_cos
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun t => f (cos t))
    simp only [cos_neg, neg_zero] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π), ← h, smul_eq_mul, smul_eq_mul]
    ring
  · rw [measureT, restrict_withDensity measurableSet_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext x
    rw [Pi.smul_apply, smul_eq_mul, one_div, mul_inv,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    symm
    rw [← Real.sqrt_inv]
    exact ENNReal.ofReal_eq_coe_nnreal (by positivity)

theorem cosineLiftLp_ae (𝕂 : Type) [RCLike 𝕂] (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    (f : Lp 𝕂 p arcsineMeasure) :
    cosineLiftLp 𝕂 p f =ᵐ[haar] fun x => f (cosPoint x) :=
  Lp.coeFn_compMeasurePreserving f cosPoint_preserving

private def revAngle : C(AngleCircle, AngleCircle) := ⟨Neg.neg, continuous_neg⟩

private lemma flipMode (k : ℤ) (x : AngleCircle) : mode k (-x) = mode (-k) x := by
  change fourier k (-x) = fourier (-k) x
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

private lemma realStable (n : ℕ) (t : XSup ℝ) (ht : t ∈ realTrigDegree n) :
    t.comp revAngle ∈ realTrigDegree n := by
  induction ht using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
  | mem a ha =>
    have h : a ∈ realTrigDegree n := Submodule.subset_span ha
    rcases ha with rfl | (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩)
    · exact h
    · have e : (cosMode k).comp revAngle = cosMode k := by
        ext x
        change (mode k (-x)).re = _
        rw [flipMode, fourier_neg, Complex.conj_re]
        rfl
      rwa [e]
    · have e : (sinMode k).comp revAngle = -sinMode k := by
        ext x
        change (mode k (-x)).im = _
        rw [flipMode, fourier_neg, Complex.conj_im]
        rfl
      rw [e]
      exact Submodule.neg_mem _ h

private lemma complexStable (n : ℕ) (t : XSup ℂ) (ht : t ∈ complexTrigDegree n) :
    t.comp revAngle ∈ complexTrigDegree n := by
  induction ht using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨k, ⟨hl, hu⟩, rfl⟩ := ha
    exact Submodule.subset_span ⟨-k, ⟨by omega, by omega⟩, (ContinuousMap.ext (flipMode k)).symm⟩

variable {𝕂 : Type} [RCLike 𝕂]

private lemma symmDist {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝕂 Y]
    (g a b : Y) (h : dist g b ≤ dist g a) :
    dist g ((2 : 𝕂)⁻¹ • (a + b)) ≤ dist g a := by
  simp only [dist_eq_norm] at *
  have e : g - (2 : 𝕂)⁻¹ • (a + b) = (2 : 𝕂)⁻¹ • ((g - a) + (g - b)) := by
    rw [show g - a + (g - b) = (2 : 𝕂) • g - (a + b) by rw [two_smul]; abel,
      smul_sub, inv_smul_smul₀ (by norm_num : (2 : 𝕂) ≠ 0)]
  rw [e, norm_smul, norm_inv, RCLike.norm_ofNat]
  linarith [norm_add_le (g - a) (g - b)]

private lemma transport {X Y : Type} [NormedAddCommGroup X] [NormedSpace 𝕂 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕂 Y]
    (n : ℕ) (V : Submodule 𝕂 (XSup 𝕂))
    (hv : (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) = V ⊓ evenSpace 𝕂)
    (hs : ∀ t ∈ V, t.comp revAngle ∈ V)
    (A : C(CosInterval, 𝕂) →ₗ[𝕂] X) (B : XSup 𝕂 →ₗ[𝕂] Y)
    (L : X → Y) (hi : Isometry L) (hc : ∀ a, L (A a) = B (cosineLift 𝕂 a))
    (f : X) (hr : ∀ t, dist (L f) (B (t.comp revAngle)) ≤ dist (L f) (B t)) :
    Metric.infDist f ((intervalPoly 𝕂 (-1) 1 n).map A : Set X) =
      Metric.infDist (L f) (V.map B : Set Y) := by
  apply le_antisymm
  · apply (Metric.le_infDist ⟨0, (V.map B).zero_mem⟩).mpr
    rintro _ ⟨t, ht, rfl⟩
    have hm : (2 : 𝕂)⁻¹ • (t + t.comp revAngle) ∈
        (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) := by
      rw [hv]
      refine ⟨V.smul_mem _ (V.add_mem ht (hs t ht)), fun x => ?_⟩
      change (2 : 𝕂)⁻¹ • (t (-x) + t (- -x)) = (2 : 𝕂)⁻¹ • (t x + t (-x))
      rw [neg_neg, add_comm]
    obtain ⟨a, ha, he⟩ := hm
    refine (Metric.infDist_le_dist_of_mem (s := ((intervalPoly 𝕂 (-1) 1 n).map A : Set X)) (y := A a) ⟨a, ha, rfl⟩).trans ?_
    rw [← hi.dist_eq f (A a), hc, he, map_smul, map_add]
    exact symmDist _ _ _ (hr t)
  · apply (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr
    rintro _ ⟨a, ha, rfl⟩
    have hm : cosineLift 𝕂 a ∈ V ⊓ evenSpace 𝕂 := by rw [← hv]; exact ⟨a, ha, rfl⟩
    rw [← hi.dist_eq f (A a), hc]
    exact Metric.infDist_le_dist_of_mem ⟨_, hm.1, rfl⟩

private lemma supTransport (n : ℕ) (V : Submodule 𝕂 (XSup 𝕂))
    (hv : (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) = V ⊓ evenSpace 𝕂)
    (hs : ∀ t ∈ V, t.comp revAngle ∈ V) (f : C(CosInterval, 𝕂)) :
    algebraicErrorSup n f = Metric.infDist (cosineLift 𝕂 f) (V : Set (XSup 𝕂)) := by
  have he : cosineLift 𝕂 f ∈ evenSpace 𝕂 := by rw [← cosineRange]; exact ⟨f, rfl⟩
  have h := transport n V hv hs LinearMap.id LinearMap.id _ (cosineIsometry 𝕂)
    (fun _ => rfl) f (by
      intro t
      simp only [LinearMap.id_apply, dist_eq_norm]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
      simpa only [ContinuousMap.sub_apply, ContinuousMap.comp_apply,
        show revAngle x = -x from rfl, he x] using
        (cosineLift 𝕂 f - t).norm_coe_le_norm (-x))
  rw [Submodule.map_id, Submodule.map_id] at h
  exact h

private lemma lpTransport (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)]
    (n : ℕ) (V : Submodule 𝕂 (XSup 𝕂))
    (hv : (intervalPoly 𝕂 (-1) 1 n).map (cosineLift 𝕂) = V ⊓ evenSpace 𝕂)
    (hs : ∀ t ∈ V, t.comp revAngle ∈ V) (f : Lp 𝕂 p arcsineMeasure) :
    algebraicErrorLp p arcsineMeasure n f = Metric.infDist (cosineLiftLp 𝕂 p f)
      (V.map (ContinuousMap.toLp p haar 𝕂).toLinearMap : Set (XLp 𝕂 p)) := by
  refine transport n V hv hs (ContinuousMap.toLp p arcsineMeasure 𝕂).toLinearMap
    (ContinuousMap.toLp p haar 𝕂).toLinearMap _ (cosineLiftLp 𝕂 p).isometry ?_ f ?_
  · intro a
    apply Lp.ext
    refine (cosineLiftLp_ae 𝕂 p _).trans (Filter.EventuallyEq.trans ?_
      (ContinuousMap.coeFn_toLp haar (cosineLift 𝕂 a)).symm)
    exact cosPoint_preserving.quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕂) arcsineMeasure a)
  · intro t
    let R : XLp 𝕂 p →ₗᵢ[𝕂] XLp 𝕂 p :=
      Lp.compMeasurePreservingₗᵢ 𝕂 _ (Measure.measurePreserving_neg haar)
    have hR (u : XLp 𝕂 p) : R u =ᵐ[haar] fun x => u (-x) :=
      Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg haar)
    have hg : R (cosineLiftLp 𝕂 p f) = cosineLiftLp 𝕂 p f := by
      apply Lp.ext
      refine (hR _).trans (((Measure.measurePreserving_neg haar).quasiMeasurePreserving.ae_eq_comp
        (cosineLiftLp_ae 𝕂 p f)).trans ?_)
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_) (cosineLiftLp_ae 𝕂 p f).symm
      intro x
      change f (cosPoint (-x)) = f (cosPoint x)
      apply congrArg f
      apply Subtype.ext
      change (mode 1 (-x)).re = (mode 1 x).re
      rw [flipMode, fourier_neg, Complex.conj_re]
    have ht : R (ContinuousMap.toLp p haar 𝕂 t) =
        ContinuousMap.toLp p haar 𝕂 (t.comp revAngle) := by
      apply Lp.ext
      refine (hR _).trans (Filter.EventuallyEq.trans ?_
        (ContinuousMap.coeFn_toLp haar (t.comp revAngle)).symm)
      exact (Measure.measurePreserving_neg haar).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := p) (𝕜 := 𝕂) haar t)
    have h := R.isometry.dist_eq (cosineLiftLp 𝕂 p f) (ContinuousMap.toLp p haar 𝕂 t)
    rw [hg, ht] at h
    exact h.le

theorem realCosineErrorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : Lp ℝ p arcsineMeasure) :
    algebraicErrorLp p arcsineMeasure n f = realErrorLp p n (cosineLiftLp ℝ p f) :=
  lpTransport p n (realTrigDegree n) (cosineReal n) (realStable n) f

theorem realCosineErrorSup (n : ℕ) (f : C(CosInterval, ℝ)) :
    algebraicErrorSup n f = realErrorSup n (cosineLift ℝ f) :=
  supTransport n (realTrigDegree n) (cosineReal n) (realStable n) f

theorem complexCosineErrorLp (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)] (n : ℕ) (f : Lp ℂ p arcsineMeasure) :
    algebraicErrorLp p arcsineMeasure n f = complexErrorLp p n (cosineLiftLp ℂ p f) :=
  lpTransport p n (complexTrigDegree n) (cosineComplex n) (complexStable n) f

theorem complexCosineErrorSup (n : ℕ) (f : C(CosInterval, ℂ)) :
    algebraicErrorSup n f = complexErrorSup n (cosineLift ℂ f) :=
  supTransport n (complexTrigDegree n) (cosineComplex n) (complexStable n) f

end JointExpansions.AN13
