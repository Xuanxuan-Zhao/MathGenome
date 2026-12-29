import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonData
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace A056
universe u

def GIidEdgesSpec.expected : Prop :=
  ∀ {d N : ℕ}, 1 ≤ d → ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure (E d)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (X : Fin N → Ω → E d), iIndepFun X P → (∀ i, HasLaw (X i) ν P) →
    ∀ r : ℝ≥0,
    (∀ᵐ w ∂P, Function.Injective (fun i => X i w)) ∧
    Integrable (fun w => (sampleEdgeCount (fun i => X i w) r : ℝ)) P ∧
    (∫ w, (sampleEdgeCount (fun i => X i w) r : ℝ) ∂P) =
      (N.choose 2 : ℝ) * ∫ x, ∫ y, (if dist x y ≤ (r : ℝ) then (1 : ℝ) else 0) ∂ν ∂ν ∧
    (N ≤ 1 ∨ r = 0 → (∫ w, (sampleEdgeCount (fun i => X i w) r : ℝ) ∂P) = 0)

end A056
