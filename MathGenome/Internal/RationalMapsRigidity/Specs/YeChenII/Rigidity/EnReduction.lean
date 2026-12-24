import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

noncomputable section

namespace YeChenII.EnReductionSpec

open RatdefsSpec (Rat ratTopology)
open ClHyperSpec (Hyperbolic NoCriticalOrbitRelations)
open CoefficientSpec (SphereCoefficient)
open FieldsSpec (JuliaField)

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- Theorem 18.1. A nonempty open set in the full degree-`d` parameter
space without hyperbolic maps contains a map with no critical orbit
relations and a nonzero bounded invariant Beltrami differential supported
on its Julia set, as a spherical-area almost-everywhere class. -/
def parameterReduction_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (U : Set (Rat d)), IsOpen U → U.Nonempty →
    (∀ f ∈ U, ¬ Hyperbolic f) →
    ∃ f ∈ U, NoCriticalOrbitRelations f ∧
      ∃ ν : SphereCoefficient Set.univ, JuliaField hd f ν ∧ ν ≠ 0

end YeChenII.EnReductionSpec
