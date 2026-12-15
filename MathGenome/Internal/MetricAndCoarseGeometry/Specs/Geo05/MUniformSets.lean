import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPathCompact
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadon
import Mathlib.Probability.ConditionalProbability

/-! Uniform endpoint laws and the interpolation sets of D03.04. -/

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Geo05.Specs.MUniformSets

open MPaths

universe u

section Uniform

variable {X : Type u} [MeasurableSpace X]

/-- The normalized restriction of the reference probability to a set of positive mass. -/
noncomputable def uniformOnValue (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0) : ProbabilityMeasure X :=
  ⟨ProbabilityTheory.cond (m : Measure X) A, ProbabilityTheory.cond_isProbabilityMeasure hA⟩

def uniformOnType :=
  ∀ {X : Type u} [MeasurableSpace X] (m : ProbabilityMeasure X) (A : Set X),
    (m : Measure X) A ≠ 0 → ProbabilityMeasure X

end Uniform

section Interpolation

variable {X : Type u} [MetricSpace X]

/-- All time-`t` points on geodesics with endpoints in the two given sets. -/
def intermediateSetValue (A₀ A₁ : Set X) (t : I) : Set X :=
  evalValue t '' (endpointsValue ⁻¹' (A₀ ×ˢ A₁))

def intermediateSetType :=
  ∀ {X : Type u} [MetricSpace X], Set X → Set X → I → Set X

end Interpolation

def uniformOn_absolutelyContinuous : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0),
    (uniformOnValue m A hA : Measure X) ≪ (m : Measure X)

def uniformOn_entropyDensity : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (m : ProbabilityMeasure X) (A : Set X)
    (hA : (m : Measure X) A ≠ 0), MeasurableSet A →
    _root_.Specs.Geo05.entropyDensity (uniformOnValue m A hA : Measure X) (m : Measure X)
      =ᵐ[(m : Measure X)] A.indicator (fun _ ↦ ((m : Measure X) A).toReal⁻¹)

def isCompact_intermediateSet : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] {A₀ A₁ : Set X},
    IsCompact A₀ → IsCompact A₁ → ∀ t : I, IsCompact (intermediateSetValue A₀ A₁ t)

def endpointLaw_ae_mem : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0),
    MeasurableSet A₀ → MeasurableSet A₁ → ∀ (plan : dynamicalPlanValue X),
    timeMarginalValue 0 plan = uniformOnValue m A₀ h₀ →
    timeMarginalValue 1 plan = uniformOnValue m A₁ h₁ →
    ∀ᵐ z ∂(endpointLawValue plan : Measure (X × X)), z ∈ A₀ ×ˢ A₁

def endpointLaw_ae_reciprocalDensity : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0),
    MeasurableSet A₀ → MeasurableSet A₁ → ∀ (plan : dynamicalPlanValue X),
    timeMarginalValue 0 plan = uniformOnValue m A₀ h₀ →
    timeMarginalValue 1 plan = uniformOnValue m A₁ h₁ →
    ∀ (N' : ℝ), 1 < N' →
    ∀ᵐ z ∂(endpointLawValue plan : Measure (X × X)),
      (_root_.Specs.Geo05.entropyDensity (timeMarginalValue 0 plan : Measure X) m z.1) ^
        (-(1 / N')) = ((m : Measure X) A₀).toReal ^ (1 / N') ∧
      (_root_.Specs.Geo05.entropyDensity (timeMarginalValue 1 plan : Measure X) m z.2) ^
        (-(1 / N')) = ((m : Measure X) A₁).toReal ^ (1 / N')

def timeMarginal_ae_mem : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : ProbabilityMeasure X) {A₀ A₁ : Set X}
    (h₀ : (m : Measure X) A₀ ≠ 0) (h₁ : (m : Measure X) A₁ ≠ 0),
    IsCompact A₀ → IsCompact A₁ → ∀ (plan : dynamicalPlanValue X),
    timeMarginalValue 0 plan = uniformOnValue m A₀ h₀ →
    timeMarginalValue 1 plan = uniformOnValue m A₁ h₁ →
    ∀ t : I, ∀ᵐ x ∂(timeMarginalValue t plan : Measure X), x ∈ intermediateSetValue A₀ A₁ t

end Geo05.Specs.MUniformSets
