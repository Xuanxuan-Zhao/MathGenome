import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Julia

namespace YeChenExp

/-- The joint hypothesis of (6.1) for the exponential map and coefficient `μ`. -/
def Standing (c : ℂ) (μ : ℂ → ℂ) : Prop :=
  c ≠ 0 ∧
    J c = Set.univ ∧
    (∀ (p : ℕ) (z : ℂ), PeriodicPoint c p z → Repelling c p z) ∧
    InvariantLineFieldOn (f c) (J c) μ

end YeChenExp
