import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeData

namespace Specs.YeChenExp.MNoTriple

/-- Under the standing recurrent regime of Section 14, the three marked
orbit sequences of Proposition 13.6 are impossible. -/
def no_three_marked_orbits_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ¬ ∃ s : ℕ → MThreeData.ThreeMarkedOrbitData, MThreeData.Admissible c Filter.atTop s

end Specs.YeChenExp.MNoTriple
