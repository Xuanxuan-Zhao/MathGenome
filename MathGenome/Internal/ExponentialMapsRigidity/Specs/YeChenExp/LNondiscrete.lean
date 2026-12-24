import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverWidth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

namespace Specs.YeChenExp.LNondiscrete

open Limits Scales LReturns LRecoverWidth

/-- The group on the maximal return component is nondiscrete in the
compact-open topology. The component's avoidance of the singular limit set
is the preceding stage of the return-domain argument. -/
def returnGroup_nondiscrete_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {d : ℕ → ℕ} {a : ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r → a ≠ 0 →
    RecoveryReturn c U r d a →
    let A := returnComponent c U r d a
    Disjoint A (MSingularSet.closedSingularSet c U r) →
    ¬ DiscreteTopology (returnGroup c U r A)

end Specs.YeChenExp.LNondiscrete
