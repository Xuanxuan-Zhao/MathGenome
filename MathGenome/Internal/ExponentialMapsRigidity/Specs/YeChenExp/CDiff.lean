import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDiffDef

open MeasureTheory

namespace Specs.YeChenExp.CDiff

/-- Every positive-area measurable subset of the unit-modulus locus of a
bounded coefficient contains a positive-area compact set satisfying (2.2). -/
def exists_compact_uniform_differentiation_type : Prop :=
  ∀ (μ : ℂ → ℂ) (S : Set ℂ),
    AEMeasurable μ Base.planeArea →
    (∀ x, ‖μ x‖ ≤ 1) →
    NullMeasurableSet S Base.planeArea →
    0 < Base.planeArea S →
    (∀ x ∈ S, ‖μ x‖ = 1) →
    ∃ E : Set ℂ, E ⊆ S ∧ 0 < Base.planeArea E ∧ CDiffDef.UniformDifferentiationOn μ E

end Specs.YeChenExp.CDiff
