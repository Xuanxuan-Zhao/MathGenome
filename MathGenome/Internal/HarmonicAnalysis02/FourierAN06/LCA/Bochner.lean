import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.BochnerBound
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.DualTopologyAndDensity
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.Bochner
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.Extend

/-! Bochner's theorem for locally compact Hausdorff abelian groups. -/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal ZeroAtInfty

namespace FourierAN06.LCA

open D11.Ch19.CzeroDuality (realEmbedding complexFunctional complex_functional_ext)
open private toJordanDecomposition_toSignedMeasure from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierData
open private integralContinuousMap from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.DualTopologyAndDensity

universe u

private def compPreservingZero {X E F : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Zero E] [TopologicalSpace F] [Zero F]
    (g : E → F) (hg : Continuous g) (h0 : g 0 = 0) (f : C₀(X, E)) : C₀(X, F) where
  toFun := g ∘ f
  continuous_toFun := hg.comp f.continuous
  zero_at_infty' := h0 ▸ (hg.tendsto 0).comp (zero_at_infty f)

section ComplexIntegral

variable {X : Type u} [TopologicalSpace X]
local instance : MeasurableSpace X := borel X

private theorem complexFunctional_measureToComplex
    (ν : Measure X) [IsFiniteMeasure ν] (F : C₀(X, ℂ)) :
    complexFunctional (measureToComplex ν) F = ∫ x, F x ∂ν := by
  change D11.Ch14.ScalarIntegration.complexIntegral (measureToComplex ν) F
    (D11.Ch19.CzeroDuality.complex_czero_integrable (measureToComplex ν) F) = _
  simp only [D11.Ch14.ScalarIntegration.complexIntegral, measureToComplex,
    SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure,
    D11.Ch14.Jordan.positivePart, D11.Ch14.Jordan.negativePart,
    toJordanDecomposition_toSignedMeasure, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart,
    integral_zero_measure, sub_zero, mul_zero, add_zero]

end ComplexIntegral

section Representation

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

private theorem exists_positive_fourier_functional {b : G → ℂ} (hc : Continuous b)
    (hb : IsPositiveDefinite b) :
    ∃ A : C₀(PontryaginDual G, ℂ) →L[ℂ] ℂ,
      (∀ f, A (fourierC0 μ f) = positiveFunctional μ b f) ∧
      ∀ F : C₀(PontryaginDual G, ℂ), (∀ χ, 0 ≤ (F χ).re) → (∀ χ, (F χ).im = 0) →
        (A F).im = 0 ∧ 0 ≤ (A F).re := by
  obtain ⟨Λ, hΛ, _⟩ := positiveFunctional_continuousLinear μ b hc hb
  let A := Λ.toLinearMap.extendOfNorm (fourierC0 μ).toLinearMap
  have hbound : ∀ f, ‖Λ f‖ ≤ (b 1).re * ‖fourierC0 μ f‖ := by
    intro f
    rw [hΛ f, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_eq_iSup_norm]
    exact positiveFunctional_fourier_bound μ b hc hb f
  have hA (f : G →₁[μ] ℂ) : A (fourierC0 μ f) = positiveFunctional μ b f :=
    (LinearMap.extendOfNorm_eq (denseRange_fourierC0 μ) ⟨_, hbound⟩ f).trans (hΛ f)
  refine ⟨A, hA, ?_⟩
  have hsquare (H : C₀(PontryaginDual G, ℂ)) :
      (A (H * star H)).im = 0 ∧ 0 ≤ (A (H * star H)).re := by
    refine (denseRange_fourierC0 μ).induction
      (P := fun H => (A (H * star H)).im = 0 ∧ 0 ≤ (A (H * star H)).re) ?_ ?_ H
    · rintro _ ⟨f, rfl⟩
      have heq : fourierC0 μ f * star (fourierC0 μ f) =
          fourierC0 μ (convolution μ f (involutionL1 μ f)) := by
        apply ZeroAtInftyContinuousMap.ext
        intro χ
        change fourier μ f χ * conj (fourier μ f χ) =
          fourier μ (convolution μ f (involutionL1 μ f)) χ
        rw [fourier_convolution, fourier_involution]
      rw [heq, hA]
      exact positiveConvolution_square μ b hc hb f
    · have hAcont : Continuous (fun H : C₀(PontryaginDual G, ℂ) => A (H * star H)) :=
        A.continuous.comp (continuous_id.mul continuous_star)
      exact (isClosed_eq (Complex.continuous_im.comp hAcont) continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_re.comp hAcont))
  intro F hF hFi
  let g (z : ℂ) : ℂ := (Real.sqrt z.re : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp Complex.continuous_re)
  let H := compPreservingZero g hg (by simp [g]) F
  have hH : H * star H = F := by
    apply ZeroAtInftyContinuousMap.ext
    intro χ
    change (Real.sqrt (F χ).re : ℂ) * conj (Real.sqrt (F χ).re : ℂ) = F χ
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hF χ)]
    exact Complex.ext rfl (hFi χ).symm
  simpa only [hH] using hsquare H

private theorem exists_fourier_representative {b : G → ℂ} (hc : Continuous b)
    (hb : IsPositiveDefinite b) :
    ∃ (ν : Measure (PontryaginDual G)) (_ : IsFiniteMeasure ν), ν.Regular ∧
      ∀ f, complexFunctional (measureToComplex ν) (fourierC0 μ f) =
        positiveFunctional μ b f := by
  obtain ⟨A, hA, hpos⟩ := exists_positive_fourier_functional μ hc hb
  let P := Complex.reCLM.comp ((A.restrictScalars ℝ).comp realEmbedding)
  have hP (f : C₀(PontryaginDual G, ℝ)) (hf : ∀ χ, 0 ≤ f χ) : 0 ≤ P f :=
    (hpos (realEmbedding f) (fun χ => show 0 ≤ ((f χ : ℝ) : ℂ).re from hf χ)
      (fun χ => Complex.ofReal_im (f χ))).2
  obtain ⟨ν, hν, hfin, hrep⟩ := D11.Ch19.CzeroDuality.positive_representation P hP
  let : IsFiniteMeasure ν := hfin
  refine ⟨ν, hfin, (D11.Ch18.isRadon_iff_regular ν).mp hν, ?_⟩
  have hreal (f : C₀(PontryaginDual G, ℝ)) (hf : ∀ χ, 0 ≤ f χ) :
      complexFunctional (measureToComplex ν) (realEmbedding f) = A (realEmbedding f) := by
    rw [complexFunctional_measureToComplex]
    change (∫ χ, (f χ : ℂ) ∂ν) = _
    rw [integral_complex_ofReal, ← hrep f]
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      exact (hpos (realEmbedding f) (fun χ => show 0 ≤ ((f χ : ℝ) : ℂ).re from hf χ)
        (fun χ => Complex.ofReal_im (f χ))).1.symm
  have hAν : complexFunctional (measureToComplex ν) = A := by
    apply complex_functional_ext
    intro f
    let p := compPreservingZero (fun r : ℝ => max r 0) (continuous_id.max continuous_const)
      (max_self 0) f
    let n := compPreservingZero (fun r : ℝ => max r 0) (continuous_id.max continuous_const)
      (max_self 0) (-f)
    have hp (χ : PontryaginDual G) : 0 ≤ p χ := le_max_right _ _
    have hn (χ : PontryaginDual G) : 0 ≤ n χ := le_max_right _ _
    have hf : f = p - n := by
      ext χ
      change f χ = max (f χ) 0 - max (-(f χ)) 0
      rcases le_total (f χ) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    rw [hf, map_sub, map_sub, map_sub, hreal p hp, hreal n hn]
  intro f
  rw [hAν, hA]

end Representation

section Transform

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- Restricting the integral to a compact set gives a continuous function of the
group argument, and finite Radon mass bounds the discarded integral uniformly. -/
theorem continuous_inversePositive
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] [ν.Regular] :
    Continuous (inversePositive ν) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨K, _, hK, hνK⟩ := (MeasurableSet.univ (α := PontryaginDual G)).exists_isCompact_sdiff_lt
    (measure_ne_top ν univ) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  rw [← compl_eq_univ_sdiff] at hνK
  let T (x : G) : ℂ := ∫ χ in K, characterEval x χ ∂ν
  have hT : Continuous T := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let m : Measure K := ν.comap Subtype.val
    have hm : IsFiniteMeasure m := ⟨by
      rw [show m = ν.comap Subtype.val from rfl,
        (MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, Subtype.coe_image_univ]
      exact measure_lt_top ν K⟩
    let e (x : G) : C(K, ℂ) :=
      ⟨fun χ => characterEval x χ.val, (continuous_characterEval x).comp continuous_subtype_val⟩
    have he : Continuous e := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : G × K => characterEval p.1 p.2.val)
      have hcoe : Continuous (Subtype.val : K → PontryaginDual G) := continuous_subtype_val
      exact continuous_subtype_val.comp
        ((continuous_eval : Continuous (fun p : (G →ₜ* Circle) × G => p.1 p.2)).comp
          ((hcoe.comp continuous_snd).prodMk continuous_fst))
    have heq (x : G) : integralContinuousMap m (e x) = T x := by
      change (∫ χ : K, characterEval x χ.val ∂(ν.comap Subtype.val)) = _
      exact integral_subtype_comap hK.measurableSet (characterEval x)
    rw [← show (integralContinuousMap m) ∘ e = T from funext heq]
    exact (integralContinuousMap m).continuous.comp he
  have htail (x : G) : dist (inversePositive ν x) (T x) < ε / 3 := by
    rw [dist_eq_norm]
    change ‖(∫ χ, characterEval x χ ∂ν) - ∫ χ in K, characterEval x χ ∂ν‖ < ε / 3
    have h := norm_integral_sub_setIntegral_le (μ := ν)
      (ae_of_all _ fun χ => (norm_characterEval x χ).le)
      hK.measurableSet (integrable_characterEval ν x)
    rw [mul_one] at h
    exact h.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hνK)
  filter_upwards [Metric.tendsto_nhds.mp hT.continuousAt (ε / 3) hδ] with x hx
  have h := dist_triangle4 (inversePositive ν x) (T x) (T x₀) (inversePositive ν x₀)
  rw [dist_comm (T x₀)] at h
  linarith [htail x, htail x₀]

omit [LocallyCompactSpace G] in
private theorem inversePositive_one
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] :
    inversePositive ν (1 : G) = ((ν univ).toReal : ℂ) := by
  simp [inversePositive, characterEval, measureReal_def]

end Transform

section Identification

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

omit [T2Space G] [μ.Regular] in
private theorem continuous_eq_of_compact_integrals {g h : G → ℂ}
    (hg : Continuous g) (hh : Continuous h)
    (htest : ∀ f : C_c(G, ℂ), (∫ x, f x * g x ∂μ) = ∫ x, f x * h x ∂μ) :
    g = h := by
  funext y
  by_contra hne
  obtain ⟨u, huc, hu0, huy⟩ := exists_continuous_nonneg_pos y
  let d (x : G) := g x - h x
  have hd : Continuous d := hg.sub hh
  have hdne : d y ≠ 0 := sub_ne_zero.mpr hne
  have huC : HasCompactSupport (fun x => (u x : ℂ)) :=
    huc.comp_left Complex.ofReal_zero
  let f : C_c(G, ℂ) :=
    ⟨⟨fun x => (u x : ℂ) * conj (d x),
      (Complex.continuous_ofReal.comp u.continuous).mul (continuous_star.comp hd)⟩, huC.mul_right⟩
  have hInt (k : G → ℂ) (hk : Continuous k) : Integrable (fun x => f x * k x) μ :=
    (f.continuous.mul hk).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hf0 : (∫ x, f x * d x ∂μ) = 0 := by
    simp only [d, mul_sub, integral_sub (hInt g hg) (hInt h hh), htest f, sub_self]
  let r (x : G) := u x * Complex.normSq (d x)
  have hr : Continuous r := u.continuous.mul (Complex.continuous_normSq.comp hd)
  have hrC : HasCompactSupport r := huc.mul_right
  have hprod (x : G) : f x * d x = (r x : ℂ) := by
    change ((u x : ℂ) * conj (d x)) * d x = ((u x * Complex.normSq (d x) : ℝ) : ℂ)
    rw [mul_assoc, mul_comm (conj (d x)), Complex.mul_conj, Complex.ofReal_mul]
  simp_rw [hprod, integral_complex_ofReal] at hf0
  have hpos := integral_pos_of_integrable_nonneg_nonzero hr
    (hr.integrable_of_hasCompactSupport hrC : Integrable r μ)
    (fun x => mul_nonneg (hu0 x) (Complex.normSq_nonneg (d x)))
    (mul_ne_zero huy (fun hz => hdne (Complex.normSq_eq_zero.mp hz)))
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hf0)

include μ in
private theorem exists_inversePositive {b : G → ℂ} (hc : Continuous b)
    (hb : IsPositiveDefinite b) :
    ∃ (ν : Measure (PontryaginDual G)) (_ : IsFiniteMeasure ν),
      ν.Regular ∧ b = inversePositive ν := by
  obtain ⟨ν, hfin, hν, hrep⟩ := exists_fourier_representative μ hc hb
  let : IsFiniteMeasure ν := hfin
  let : ν.Regular := hν
  refine ⟨ν, hfin, hν, ?_⟩
  have htest (f : C_c(G, ℂ)) :
      (∫ x, f x * b x⁻¹ ∂μ) = ∫ x, f x * inversePositive ν x⁻¹ ∂μ := by
    have h := hrep ((f.integrable (μ := μ)).toL1 f)
    change complexFunctional (measureToComplex ν) (fourierCompactC0 μ f) =
      positiveFunctional μ b ((f.integrable (μ := μ)).toL1 f) at h
    rw [complexFunctional_fourierCompactC0 μ _ (isComplexRadon_ofMeasure ν),
      inverseComplex_ofMeasure] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards [(f.integrable (μ := μ)).coeFn_toL1] with x hx
    rw [hx]
  have heq := continuous_eq_of_compact_integrals μ (hc.comp continuous_inv)
    ((continuous_inversePositive ν).comp continuous_inv) htest
  funext x
  simpa only [Function.comp_apply, inv_inv] using congrFun heq x⁻¹

include μ in
private theorem inversePositive_injective
    (ν η : Measure (PontryaginDual G)) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    [ν.Regular] [η.Regular] (h : inversePositive ν = inversePositive η) : ν = η := by
  have hEq : measureToComplex ν = measureToComplex η := by
    apply inverse_complex_injective μ (isComplexRadon_ofMeasure ν) (isComplexRadon_ofMeasure η)
    change inverseComplex (measureToComplex ν) = inverseComplex (measureToComplex η)
    simpa only [inverseComplex_ofMeasure] using h
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  simpa only [measureToComplex, SignedMeasure.re_toComplexMeasure]
    using congrArg ComplexMeasure.re hEq

end Identification

/-- Bochner's theorem, including uniqueness and the total mass of the representative. -/
theorem bochner : Specs.FourierAN06.LCA.bochnerProp := by
  intro G _ _ _ _ _ b hc
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ := Measure.haarMeasure (Classical.choice (inferInstance : Nonempty (PositiveCompacts G)))
  change (IsPositiveDefinite b ↔ ∃! ν : Measure (PontryaginDual G),
    ∃ _ : IsFiniteMeasure ν, ν.Regular ∧ b = inversePositive ν) ∧
    (∀ (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν], ν.Regular →
      b = inversePositive ν → ((ν univ).toReal : ℂ) = b 1)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hb
    obtain ⟨ν, hfin, hν, heq⟩ := exists_inversePositive μ hc hb
    let : IsFiniteMeasure ν := hfin
    let : ν.Regular := hν
    refine ⟨ν, ⟨hfin, hν, heq⟩, ?_⟩
    rintro η ⟨hηfin, hη, hηeq⟩
    let : IsFiniteMeasure η := hηfin
    let : η.Regular := hη
    exact inversePositive_injective μ η ν (hηeq.symm.trans heq)
  · rintro ⟨ν, ⟨hfin, _, heq⟩, _⟩
    let : IsFiniteMeasure ν := hfin
    rw [heq]
    exact inversePositive_positiveDefinite ν
  · intro ν _ _ h
    rw [h, inversePositive_one]

end FourierAN06.LCA
