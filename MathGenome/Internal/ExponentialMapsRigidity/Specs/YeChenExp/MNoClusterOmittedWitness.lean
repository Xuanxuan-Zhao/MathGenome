import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Set

namespace Specs.YeChenExp.MNoClusterOmittedWitness

open CPuzzleDef (PuzzleBoundary)
open Limits (FreeUltrafilter)
open MRegime (MRegime)
open MRegular (regularLocus)
open MSingularSet (closedSingularSet cutoffSingularSet)
open Scales (IsScale)

/-- A small nonzero point of the closed singular set in the base of the
continuation covering, outside the regular locus. -/
def exists_omitted_singular_value_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r → ∀ δ : ℝ, 0 < δ →
      ∃ v ∈ closedSingularSet c U r, 0 < ‖v‖ ∧ ‖v‖ < δ / 2 ∧
        v ∉ insert 0 (cutoffSingularSet c U r δ) ∧ v ∉ regularLocus U r μ

end Specs.YeChenExp.MNoClusterOmittedWitness
