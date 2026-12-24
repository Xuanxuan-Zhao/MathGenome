import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MSourceBound

open CPuzzleDef CHeightDef CWidthDef

/-- The source-width bound of Proposition 14.4 for relative widths. The
source points may move in a compact subset of the punctured plane with
uniform Lebesgue differentiation. -/
def source_width_bounded_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ)
    (x : ℕ → ℂ) (q m : ℕ → ℕ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → 1 ≤ K →
    (∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A) →
    (∀ n, ‖μ (x n)‖ = 1) → M131.UniformDiskError μ x →
    (∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    (∀ n, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ (m n)) →
    (∀ n i, 1 ≤ i → i ≤ q n →
      ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) i‖) →
    Tendsto (fun n => ‖lagPoint c (x n) (q n) 0‖) atTop (𝓝 0) →
    Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) atTop atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, relativeWidth c Γ (x n) (q n) (m n) (q n) ≤ C

end Specs.YeChenExp.MSourceBound
