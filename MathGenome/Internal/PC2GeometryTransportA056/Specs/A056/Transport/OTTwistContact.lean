import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_06
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace A056.OT.Spec

/-- Costs and their first derivatives are extended arbitrarily off U.
The Euclidean gradient is represented by its associated linear functional. -/
def twistContact : Prop :=
  ∀ {d m : ℕ} {U X : Set (E d)} {Y : Set (E m)}
    [CompactSpace X] [CompactSpace Y] [Nonempty Y],
    IsOpen U → X ⊆ U →
    ∀ (c : E d × Y → ℝ) (D : E d × Y → E d →L[ℝ] ℝ),
    ContinuousOn c (U ×ˢ univ) → ContinuousOn D (U ×ˢ univ) →
    (∀ x ∈ U, ∀ y : Y, HasFDerivAt (fun z => c (z,y)) (D (x,y)) x) →
    (∀ x : X, Function.Injective fun y : Y => D (x.val,y)) →
    ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    (μ : Measure X).map Subtype.val ≪ volume →
    let C : X × Y → EReal := fun z => c (z.1.val,z.2)
    ∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ) (F : E d → ℝ),
      DualFeasible C f g ∧ (dualObjective μ ν f g : EReal) = dualValue C μ ν ∧
      (∀ x : X, F x.val = f x) ∧
      (∀ x ∈ U, IsLeast (range fun y => c (x,y) - g y) (F x)) ∧
      LocallyLipschitzOn U F ∧
      let S := {z : X × Y | f z.1 + g z.2 = c (z.1.val,z.2)}
      IsClosed S ∧
      (∀ π, IsOptimalPlan C μ ν π → ∀ᵐ z ∂(π : Measure (X × Y)), z ∈ S) ∧
      ∀ᵐ x ∂(μ : Measure X), DifferentiableAt ℝ F x.val ∧
        {y : Y | (x,y) ∈ S}.Subsingleton

end A056.OT.Spec
