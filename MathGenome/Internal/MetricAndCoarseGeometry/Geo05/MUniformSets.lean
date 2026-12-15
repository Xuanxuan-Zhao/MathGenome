import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathCompact
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MUniformSets

/-! Normalized restrictions and transport between compact sets. -/

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Geo05

universe u

section Uniform

variable {X : Type u} [MeasurableSpace X]

/-- The reference probability conditioned on a set of positive mass. -/
noncomputable abbrev uniformOn (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) : ProbabilityMeasure X :=
  Specs.MUniformSets.uniformOnValue m A hA

theorem uniformOn_absolutelyContinuous (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) :
    (uniformOn m A hA : Measure X) ≪ (m : Measure X) :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem uniformOn_entropyDensity (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) (hAm : MeasurableSet A) :
    entropyDensity (uniformOn m A hA : Measure X) (m : Measure X)
      =ᵐ[(m : Measure X)] A.indicator (fun _ ↦ ((m : Measure X) A).toReal⁻¹) := by
  let f : X → ℝ≥0∞ := A.indicator (fun _ ↦ ((m : Measure X) A)⁻¹)
  have hf : Measurable f := measurable_const.indicator hAm
  have hMeasure : (uniformOn m A hA : Measure X) = (m : Measure X).withDensity f := by
    rw [show f = A.indicator (fun _ ↦ ((m : Measure X) A)⁻¹) from rfl,
      withDensity_indicator hAm, withDensity_const]
    rfl
  change (fun x ↦ ((uniformOn m A hA : Measure X).rnDeriv m x).toReal) =ᵐ[(m : Measure X)] _
  rw [hMeasure]
  filter_upwards [Measure.rnDeriv_withDensity (m : Measure X) hf] with x hx
  rw [hx]
  by_cases hxA : x ∈ A
  · simp [f, hxA, ENNReal.toReal_inv]
  · simp [f, hxA]

private theorem uniformOn_ae_mem (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) (hAm : MeasurableSet A) :
    ∀ᵐ x ∂(uniformOn m A hA : Measure X), x ∈ A :=
  ProbabilityTheory.ae_cond_mem hAm

private theorem uniformOn_ae_reciprocalDensity (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) (hAm : MeasurableSet A) (p : ℝ) :
    ∀ᵐ x ∂(uniformOn m A hA : Measure X),
      entropyDensity (uniformOn m A hA : Measure X) (m : Measure X) x ^ (-p) =
        ((m : Measure X) A).toReal ^ p := by
  filter_upwards [(uniformOn_absolutelyContinuous m A hA).ae_le
    (uniformOn_entropyDensity m A hA hAm), uniformOn_ae_mem m A hA hAm] with x hx hxA
  rw [hx, indicator_of_mem hxA, Real.rpow_neg_eq_inv_rpow, inv_inv]

end Uniform

section Interpolation

variable {X : Type u} [MetricSpace X]

/-- The time slice of all geodesics joining the endpoint sets. -/
abbrev intermediateSet (A₀ A₁ : Set X) (t : I) : Set X :=
  Specs.MUniformSets.intermediateSetValue A₀ A₁ t

theorem isCompact_intermediateSet [CompactSpace X] {A₀ A₁ : Set X}
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁) (t : I) :
    IsCompact (intermediateSet A₀ A₁ t) := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  exact ((hA₀.prod hA₁).isClosed.preimage MPathCompact.continuous_endpoints).isCompact.image
    (MPathCompact.continuous_eval t)

variable [MeasurableSpace X] [BorelSpace X]

theorem endpointLaw_ae_mem (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0)
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (plan : DynamicalPlan X)
    (he₀ : timeMarginal 0 plan = uniformOn m A₀ h₀)
    (he₁ : timeMarginal 1 plan = uniformOn m A₁ h₁) :
    ∀ᵐ z ∂(endpointLaw plan : Measure (X × X)), z ∈ A₀ ×ˢ A₁ := by
  obtain ⟨hm₀, hm₁⟩ := endpointLaw_marginals plan
  have h₀ae : ∀ᵐ x ∂((endpointLaw plan).map Prod.fst : Measure X), x ∈ A₀ := by
    rw [hm₀, he₀]
    exact uniformOn_ae_mem m A₀ h₀ hA₀
  have h₁ae : ∀ᵐ x ∂((endpointLaw plan).map Prod.snd : Measure X), x ∈ A₁ := by
    rw [hm₁, he₁]
    exact uniformOn_ae_mem m A₁ h₁ hA₁
  exact (ae_of_ae_map measurable_fst.aemeasurable h₀ae).and
    (ae_of_ae_map measurable_snd.aemeasurable h₁ae)

theorem endpointLaw_ae_reciprocalDensity (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0)
    (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) (plan : DynamicalPlan X)
    (he₀ : timeMarginal 0 plan = uniformOn m A₀ h₀)
    (he₁ : timeMarginal 1 plan = uniformOn m A₁ h₁) (N' : ℝ) (_hN' : 1 < N') :
    ∀ᵐ z ∂(endpointLaw plan : Measure (X × X)),
      entropyDensity (timeMarginal 0 plan : Measure X) m z.1 ^ (-(1 / N')) =
        ((m : Measure X) A₀).toReal ^ (1 / N') ∧
      entropyDensity (timeMarginal 1 plan : Measure X) m z.2 ^ (-(1 / N')) =
        ((m : Measure X) A₁).toReal ^ (1 / N') := by
  obtain ⟨hm₀, hm₁⟩ := endpointLaw_marginals plan
  have h₀ae : ∀ᵐ x ∂((endpointLaw plan).map Prod.fst : Measure X),
      entropyDensity (timeMarginal 0 plan : Measure X) m x ^ (-(1 / N')) =
        ((m : Measure X) A₀).toReal ^ (1 / N') := by
    rw [hm₀, he₀]
    exact uniformOn_ae_reciprocalDensity m A₀ h₀ hA₀ (1 / N')
  have h₁ae : ∀ᵐ x ∂((endpointLaw plan).map Prod.snd : Measure X),
      entropyDensity (timeMarginal 1 plan : Measure X) m x ^ (-(1 / N')) =
        ((m : Measure X) A₁).toReal ^ (1 / N') := by
    rw [hm₁, he₁]
    exact uniformOn_ae_reciprocalDensity m A₁ h₁ hA₁ (1 / N')
  exact (ae_of_ae_map measurable_fst.aemeasurable h₀ae).and
    (ae_of_ae_map measurable_snd.aemeasurable h₁ae)

theorem timeMarginal_ae_mem [CompactSpace X] (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0)
    (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁) (plan : DynamicalPlan X)
    (he₀ : timeMarginal 0 plan = uniformOn m A₀ h₀)
    (he₁ : timeMarginal 1 plan = uniformOn m A₁ h₁) (t : I) :
    ∀ᵐ x ∂(timeMarginal t plan : Measure X), x ∈ intermediateSet A₀ A₁ t := by
  have hEndpoints := endpointLaw_ae_mem m h₀ h₁ hA₀.measurableSet hA₁.measurableSet
    plan he₀ he₁
  have hPaths := ae_of_ae_map (MPathCompact.continuous_endpoints.measurable.aemeasurable)
    hEndpoints
  exact (mem_ae_map_iff (MPathCompact.continuous_eval t).measurable.aemeasurable
    (isCompact_intermediateSet hA₀ hA₁ t).measurableSet).mpr
    (hPaths.mono fun γ hγ ↦ ⟨γ, hγ, rfl⟩)

end Interpolation

end Geo05
