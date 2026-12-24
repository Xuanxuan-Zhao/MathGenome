import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

namespace Specs.YeChenExp.NoInvariantLineFields

/-- Theorem 1.1 in coefficient form, with planar Lebesgue measurability
and the modulus and invariance equations holding almost everywhere. -/
def no_invariant_line_fields_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (μ : ℂ → ℂ),
    ¬ Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ

/-- Theorem 1.1 for measurable unoriented tangent lines on a positive-area
subset of the Julia set. -/
def no_invariant_geometric_line_fields_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (E : Set ℂ) (L : ℂ → Field.LineDirection),
    ¬ Field.InvariantGeometricLineFieldOn (Exp.f c) (Julia.J c) E L

end Specs.YeChenExp.NoInvariantLineFields
