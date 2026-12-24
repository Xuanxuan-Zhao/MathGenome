import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing

namespace Specs.YeChenExp.LContradiction

/-- The final area contradiction excludes the joint hypotheses of (6.1). -/
def no_standing_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), ¬ Standing.Standing_value c μ

end Specs.YeChenExp.LContradiction
