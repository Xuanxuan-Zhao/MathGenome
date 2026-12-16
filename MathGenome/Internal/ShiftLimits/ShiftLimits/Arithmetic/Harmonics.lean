import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.Harmonics
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.OrdinaryStructure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.OrdinaryStructure
open MeasureTheory ProbabilityTheory

namespace ShiftLimits

noncomputable section

/-- The erased conditional moment on the canonical path law pulls back to
the erased moment on the independent product realization. -/
private theorem erasedMoment_comp_multiplyPaths {X Y : ProcessLaw Circle}
    {ν : ProbabilityMeasure Circle} (h : IsNoiseRepresentation X Y ν) (a : ℤ) :
    let μ := (productRealization Y ν).toMeasure
    let I : Set ℤ := {i | i ≠ 0}
    let χ (z : Circle) : ℂ := (z : ℂ) ^ a
    (siteConditionalExpectation X.toMeasure I id 0 χ ∘ multiplyPaths)
      =ᵐ[μ] siteConditionalExpectation μ I multiplyPaths 0 χ := by
  let μ := (productRealization Y ν).toMeasure
  let I : Set ℤ := {i | i ≠ 0}
  let χ (z : Circle) : ℂ := (z : ℂ) ^ a
  let O := observedPath I (id : Path Circle → Path Circle)
  let L (x : Path Circle) := x 0
  have hχ : Continuous χ :=
    continuous_subtype_val.zpow₀ a (fun z : Circle => Or.inl (Circle.coe_ne_zero z))
  have hO : Measurable O := measurable_observedPath measurable_id
  have hL : Measurable L := measurable_pi_apply 0
  have hmap : MeasurePreserving multiplyPaths μ X.toMeasure :=
    ⟨measurable_multiplyPaths, congrArg ProbabilityMeasure.toMeasure h.2.2.symm⟩
  have hint : Integrable (χ ∘ L) X.toMeasure :=
    Integrable.of_bound (hχ.measurable.comp hL).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simp [χ, norm_zpow])
  have hint' : Integrable (fun p => χ (multiplyPaths p 0)) μ :=
    Integrable.of_bound (hχ.measurable.comp (hL.comp measurable_multiplyPaths)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by simp [χ, norm_zpow])
  have hcanon := siteConditionalExpectation_ae_eq_integral X.toMeasure I 0
    measurable_id hχ.stronglyMeasurable hint
  have hprod := siteConditionalExpectation_ae_eq_integral μ I 0
    measurable_multiplyPaths hχ.stronglyMeasurable hint'
  have hk : condDistrib L O X.toMeasure
      =ᵐ[μ.map (O ∘ multiplyPaths)]
        condDistrib (L ∘ multiplyPaths) (O ∘ multiplyPaths) μ := by
    obtain ⟨_, _, rfl⟩ := h
    exact condDistrib_map hO.aemeasurable hL.aemeasurable measurable_multiplyPaths.aemeasurable
  change (siteConditionalExpectation X.toMeasure I id 0 χ ∘ multiplyPaths) =ᵐ[μ]
    siteConditionalExpectation μ I multiplyPaths 0 χ
  filter_upwards [hmap.quasiMeasurePreserving.ae_eq_comp hcanon,
    ae_of_ae_map (hO.comp measurable_multiplyPaths).aemeasurable hk, hprod] with p hp hk' hq
  exact hp.trans ((congrArg (fun m : Measure Circle => ∫ z, χ z ∂m) hk').trans hq.symm)

private theorem erasedMoment_zero_iff {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) (a : ℤ) :
    siteConditionalExpectation X.toMeasure {i | i ≠ 0} id 0 (fun z : Circle => (z : ℂ) ^ a)
      =ᵐ[X.toMeasure] 0 ↔ MomentsSpec.fourierMoment ν a = 0 := by
  let μ := (productRealization Y ν).toMeasure
  let F := siteConditionalExpectation X.toMeasure {i | i ≠ 0} id 0
    (fun z : Circle => (z : ℂ) ^ a)
  have hμ : μ.map multiplyPaths = X.toMeasure :=
    congrArg ProbabilityMeasure.toMeasure h.2.2.symm
  have hF : Measurable F := by
    have hobs : observationField {i | i ≠ 0} (id : Path Circle → Path Circle) ≤
        (inferInstance : MeasurableSpace (Path Circle)) :=
      (measurable_observedPath measurable_id).comap_le
    exact stronglyMeasurable_condExp.measurable.mono hobs le_rfl
  have hprod : ∀ᵐ p ∂μ, F (multiplyPaths p) = (p.1 0 : ℂ) ^ a * MomentsSpec.fourierMoment ν a := by
    filter_upwards [erasedMoment_comp_multiplyPaths h a, erasureMoments h] with p hp hq
    exact hp.trans (hq 0 false a)
  have hzero : (∀ᵐ x ∂X.toMeasure, F x = 0) ↔ ∀ᵐ p ∂μ, F (multiplyPaths p) = 0 := by
    rw [← hμ, ae_map_iff measurable_multiplyPaths.aemeasurable
      (measurableSet_eq_fun hF measurable_const)]
  change (∀ᵐ x ∂X.toMeasure, F x = 0) ↔ _
  rw [hzero]
  constructor
  · intro hz
    obtain ⟨p, hp, hp0⟩ := (hprod.and hz).exists
    exact (mul_eq_zero.mp (hp.symm.trans hp0)).resolve_left
      (zpow_ne_zero _ (Circle.coe_ne_zero (p.1 0)))
  · intro hz
    filter_upwards [hprod] with p hp
    simpa [hz] using hp

/-- Strong aperiodicity, vanishing erased conditional moments in every ordinary
limit, and vanishing noise Fourier coefficients in every representation are equivalent. -/
theorem harmonics_conditional (hstructure : OrdinaryStructureSpec.statement) :
    HarmonicsSpec.statement := by
  intro f a ha
  refine ⟨harmonicDistance_iff f a ha, ?_⟩
  constructor
  · intro h X Y ν hX hrep
    exact (erasedMoment_zero_iff hrep a).mp (h X hX)
  · intro h X hX
    obtain ⟨Y, ν, hrep⟩ := hstructure f X hX
    exact (erasedMoment_zero_iff hrep a).mpr (h X Y ν hX hrep)

end

end ShiftLimits

theorem _root_.«ShiftLimits».«harmonics» : _root_.«ShiftLimits».«HarmonicsSpec».«statement» :=
  @_root_.«ShiftLimits».«harmonics_conditional» (@_root_.«ShiftLimits».«ordinaryStructure»)
