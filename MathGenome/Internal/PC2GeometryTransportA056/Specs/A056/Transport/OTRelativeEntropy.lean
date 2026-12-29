import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def relativeEntropy_density : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ m : ProbabilityMeasure X) {u : X → ℝ},
    AEMeasurable u (m : Measure X) → (∀ᵐ x ∂(m : Measure X), 0 ≤ u x) →
    (m : Measure X).withDensity (fun x => ENNReal.ofReal (u x)) = (μ : Measure X) →
    relativeEntropy μ m = integral (m : Measure X) (fun x => ↑(u x * Real.log (u x)))

def relativeEntropy_nonneg : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ m : ProbabilityMeasure X), 0 ≤ relativeEntropy μ m

def relativeEntropy_self : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (m : ProbabilityMeasure X), relativeEntropy m m = 0

def relativeEntropy_borel : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ m : ProbabilityMeasure X),
    relativeEntropy μ m =
      ⨆ (f : X → ℝ) (_ : Measurable f) (_ : ∃ C : ℝ, ∀ x, |f x| ≤ C),
        (((∫ x, f x ∂(μ : Measure X)) -
          Real.log (∫ x, Real.exp (f x) ∂(m : Measure X)) : ℝ) : EReal)

end A056.OT.Spec
