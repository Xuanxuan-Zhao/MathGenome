import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

namespace Specs.YeChenExp.Standing

abbrev Standing_type := ℂ → (ℂ → ℂ) → Prop

/-- The joint hypothesis of (6.1) for a specified coefficient. -/
def Standing_value : Standing_type := fun c μ =>
  c ≠ 0 ∧
    Julia.J c = Set.univ ∧
    (∀ (p : ℕ) (z : ℂ), Exp.PeriodicPoint c p z → Exp.Repelling c p z) ∧
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ

end Specs.YeChenExp.Standing
