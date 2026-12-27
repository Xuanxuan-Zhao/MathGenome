import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_01

namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace

/-- Closedness in the subspace of covectors over Ω off the zero section. -/
def wavefrontSet_isClosed : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω),
    IsClosed {p : {q : Space d × Space d // q.1 ∈ Ω ∧ q.2 ≠ 0} |
      p.val ∈ wavefrontSetValue u}

def wavefrontSet_conic : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω)
    (x ξ : Space d) (t : ℝ), 0 < t →
      ((x, t • ξ) ∈ wavefrontSetValue u ↔ (x, ξ) ∈ wavefrontSetValue u)

end JointAnalysis.AN11.Expected
