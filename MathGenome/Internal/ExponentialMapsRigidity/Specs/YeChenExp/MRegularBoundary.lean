import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter

namespace Specs.YeChenExp.MRegularBoundary

open CPuzzleDef Limits MRegime MRegular MSingularSet Scales

/-- Equation (17.1). The closure of the candidate singular set is disjoint from
the regular locus, is unbounded, and has no isolated points. -/
def regularLocus_disjoint_closedSingularSet_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    Disjoint (regularLocus U r μ) (closedSingularSet c U r) ∧
    ¬ Bornology.IsBounded (closedSingularSet c U r) ∧
    ∀ z ∈ closedSingularSet c U r, AccPt z (𝓟 (closedSingularSet c U r))

end Specs.YeChenExp.MRegularBoundary
