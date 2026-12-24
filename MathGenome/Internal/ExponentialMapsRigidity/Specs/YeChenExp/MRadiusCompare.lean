import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

namespace Specs.YeChenExp.MRadiusCompare

open MRegime CPuzzleDef

/-- For the fixed parameter and puzzle boundary, the central conformal
radius and the least positive singular orbit modulus are comparable
uniformly at every positive depth. -/
def radius_compare_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime c μ → PuzzleBoundary c Γ →
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
      ∀ N : ℕ, 1 ≤ N →
        L * (Exp.b c N).toReal ≤ centralRadius c Γ N ∧
        centralRadius c Γ N ≤ U * (Exp.b c N).toReal

end Specs.YeChenExp.MRadiusCompare
