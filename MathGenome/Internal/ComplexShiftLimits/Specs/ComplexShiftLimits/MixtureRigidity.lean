import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

open Set MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.MixtureRigiditySpec

/-- An ergodic probability is extreme among the invariant probabilities of the same map. -/
def ergodicIsExtreme : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ],
    Ergodic T μ →
      μ ∈ extremePoints ℝ≥0∞ {ν : Measure X | MeasurePreserving T ν ν ∧ IsProbabilityMeasure ν}

/-- If the barycenter of a probability mixture of invariant probabilities is ergodic,
then almost every constituent equals the barycenter. The measurable structures of
standard Borel law spaces are countably generated. -/
def ae_eq_of_ergodic_mixture : Prop :=
  ∀ {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {T : X → X}
    {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : A → Measure X},
    AEMeasurable κ ρ →
    (∀ᵐ a ∂ρ, IsProbabilityMeasure (κ a) ∧ MeasurePreserving T (κ a) (κ a)) →
    ρ.bind κ = μ → Ergodic T μ →
    ∀ᵐ a ∂ρ, κ a = μ

end ComplexShiftLimits.MixtureRigiditySpec
