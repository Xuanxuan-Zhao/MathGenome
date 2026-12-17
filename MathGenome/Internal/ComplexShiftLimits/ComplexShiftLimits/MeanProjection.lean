import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanProjection
import Mathlib.Dynamics.Ergodic.Function

open Filter Function MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace ComplexShiftLimits.MeanProjection

abbrev invariantField : Specs.InvariantField := Specs.invariantFieldValue

noncomputable abbrev koopman : Specs.Koopman := Specs.koopmanValue

private theorem starProjection_eq_of_eq
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {V W : Submodule 𝕜 E} [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (h : V = W) : V.starProjection = W.starProjection := by
  subst W
  rfl

theorem unitaryMeanProjection : Specs.UnitaryMeanProjection := by
  intro 𝕜 E _ _ _ _ T x
  let U := T.toLinearIsometry.toContinuousLinearMap
  have h := U.tendsto_birkhoffAverage_orthogonalProjection
    T.toLinearIsometry.norm_toContinuousLinearMap_le x
  exact h

theorem twistedMeanProjection : Specs.TwistedMeanProjection := by
  intro E _ _ _ T z hz x
  let U := T.toLinearIsometry.toContinuousLinearMap
  let A : E →L[ℂ] E := conj z • U
  let B : E →L[ℂ] E := z • 1
  have hA : ‖A‖ ≤ 1 := by
    simpa [A, norm_smul, Complex.norm_conj, hz] using
      T.toLinearIsometry.norm_toContinuousLinearMap_le
  have hz' : conj z * z = 1 := by simp [Complex.conj_mul', hz]
  have heq : A.eqLocus (1 : E →L[ℂ] E) = U.eqLocus B := by
    ext y
    change (conj z • U y = y) ↔ U y = z • y
    constructor
    · intro hy
      have h := congrArg (z • ·) hy
      rwa [smul_smul, mul_comm z, hz', one_smul] at h
    · intro hy
      rw [hy, smul_smul, hz', one_smul]
  have h := A.tendsto_birkhoffAverage_orthogonalProjection hA x
  change Tendsto (fun N => birkhoffAverage ℂ A id N x) atTop
    (𝓝 ((U.eqLocus B).starProjection x))
  change Tendsto (fun N => birkhoffAverage ℂ A id N x) atTop
    (𝓝 ((A.eqLocus (1 : E →L[ℂ] E)).starProjection x)) at h
  rwa [starProjection_eq_of_eq heq] at h

section Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}

theorem measurableSet_invariantField {A : Set Ω} :
    MeasurableSet[invariantField μ T] A ↔ MeasurableSet A ∧ T ⁻¹' A =ᵐ[μ] A := Iff.rfl

theorem invariantField_le : invariantField μ T ≤ mΩ :=
  fun _ h => (measurableSet_invariantField.mp h).1

/-- Each event in the completed invariant field has a strictly invariant measurable
representative. -/
theorem invariantEvent_iff_exists_strictRepresentative
    (hT : MeasurePreserving T μ μ) {A : Set Ω} :
    (NullMeasurableSet A μ ∧ T ⁻¹' A =ᵐ[μ] A) ↔
      ∃ B : Set Ω, MeasurableSet B ∧ B =ᵐ[μ] A ∧ T ⁻¹' B = B := by
  refine ⟨fun h => hT.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae h.1 h.2, ?_⟩
  rintro ⟨B, hB, hBA, hTB⟩
  exact ⟨hB.nullMeasurableSet.congr hBA,
    (hT.quasiMeasurePreserving.preimage_ae_eq hBA.symm).trans (hTB.eventuallyEq.trans hBA)⟩

theorem koopman_fixed_iff_ae (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) :
    koopman hT f = f ↔ (f : Ω → ℂ) ∘ T =ᵐ[μ] (f : Ω → ℂ) := by
  have h : ⇑(koopman hT f) =ᵐ[μ] (f : Ω → ℂ) ∘ T :=
    Lp.coeFn_compMeasurePreserving f hT
  rw [Lp.ext_iff]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem fixedSubspace : Specs.FixedSubspace := by
  intro Ω mΩ μ _ T hT
  ext f
  change (koopman hT f = f) ↔ f ∈ lpMeas ℂ ℂ (invariantField μ T) 2 μ
  rw [koopman_fixed_iff_ae, mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro hf
    obtain ⟨g, hg, hfg⟩ := Lp.aestronglyMeasurable f
    have hgg : g ∘ T =ᵐ[μ] g :=
      (hT.quasiMeasurePreserving.ae_eq_comp hfg).symm.trans (hf.trans hfg)
    have hgI : Measurable[invariantField μ T] g := by
      intro A hA
      exact measurableSet_invariantField.mpr ⟨hg.measurable hA, hgg.preimage A⟩
    exact ⟨g, hgI.stronglyMeasurable, hfg⟩
  · rintro ⟨g, hg, hfg⟩
    have hgg : g ∘ T =ᵐ[μ] g := by
      apply EventuallyEq.of_forall_separating_preimage MeasurableSet
      intro A hA
      exact (measurableSet_invariantField.mp (hg.measurable hA)).2
    exact (hT.quasiMeasurePreserving.ae_eq_comp hfg).trans (hgg.trans hfg.symm)

theorem ergodicIffFixedConstants : Specs.ErgodicIffFixedConstants := by
  intro Ω mΩ μ _ T hT
  change Ergodic T μ ↔ ∀ f : Lp ℂ 2 μ, koopman hT f = f ↔ _
  constructor
  · intro h f
    rw [koopman_fixed_iff_ae]
    refine ⟨h.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable f), ?_⟩
    rintro ⟨c, hc⟩
    exact (hT.quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm
  · intro h
    apply Ergodic.of_preimage_eq hT
    intro A hA hTA
    let f : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) 1
    have hf : (f : Ω → ℂ) =ᵐ[μ] A.indicator (fun _ => (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have hAI : MeasurableSet[invariantField μ T] A :=
      measurableSet_invariantField.mpr ⟨hA, hTA.eventuallyEq⟩
    have hm : f ∈ lpMeas ℂ ℂ (invariantField μ T) 2 μ :=
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ⟨_, stronglyMeasurable_const.indicator hAI, hf⟩
    have hf_fixed : f ∈ (koopman hT).eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      (fixedSubspace hT).symm ▸ hm
    obtain ⟨c, hc⟩ := (h f).mp hf_fixed
    have hconst := hf.symm.trans hc
    rw [eventuallyEmptyOrUniv_iff]
    by_cases h1 : c = 1
    · left
      filter_upwards [hconst] with x hx
      by_contra hn
      simp [Set.indicator_of_notMem hn, h1] at hx
    · right
      filter_upwards [hconst] with x hx hxA
      exact h1 (by simpa [Set.indicator_of_mem hxA] using hx.symm)

theorem koopmanMeanProjection : Specs.KoopmanMeanProjection := by
  intro Ω mΩ μ _ T hT f
  refine ⟨invariantField_le, ?_⟩
  let hfield : Fact (invariantField μ T ≤ mΩ) := ⟨invariantField_le⟩
  let pullback : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ T hT
  let U := pullback.toContinuousLinearMap
  have hU := pullback.norm_toContinuousLinearMap_le
  have h := U.tendsto_birkhoffAverage_orthogonalProjection hU f
  change Tendsto (fun N => birkhoffAverage ℂ U id N f) atTop
    (𝓝 ((lpMeas ℂ ℂ (invariantField μ T) 2 μ).starProjection f))
  change Tendsto (fun N => birkhoffAverage ℂ U id N f) atTop
    (𝓝 ((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).starProjection f)) at h
  have hfixed : U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      lpMeas ℂ ℂ (invariantField μ T) 2 μ := fixedSubspace hT
  rwa [starProjection_eq_of_eq hfixed] at h

end Probability

end ComplexShiftLimits.MeanProjection
