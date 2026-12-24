import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

noncomputable section

open Function
open scoped ENNReal

namespace Specs.YeChenExp.MInverseRadius

abbrev IsMarkedInverseBranch_type := ℂ → ℕ → ℂ → ℝ → (ℂ → ℂ) → Prop

/-- The inverse branch on the disk about the time-`j` image of `x`,
with the inverse marked by its value `x` at the center. -/
def IsMarkedInverseBranch : IsMarkedInverseBranch_type := fun c j x r g =>
  let F := (Exp.f c)^[j]
  let U := Base.disk (F x) r
  Base.UnivalentOn U g ∧ Set.RightInvOn g F U ∧ g (F x) = x

abbrev inverseRadius_type := ℂ → ℕ → ℂ → ℝ≥0∞

/-- The extended supremum of the positive radii admitting a marked inverse branch. -/
def inverseRadius : inverseRadius_type := fun c j x =>
  sSup (ENNReal.ofReal '' {r : ℝ | 0 < r ∧ ∃ g, IsMarkedInverseBranch c j x r g})

abbrev truncatedInverseRadius_type := ℂ → ℕ → ℂ → ℝ≥0∞

/-- The inverse radius capped at one, denoted by `s_j(x)` in the paper. -/
def truncatedInverseRadius : truncatedInverseRadius_type := fun c j x =>
  min 1 (inverseRadius c j x)

end Specs.YeChenExp.MInverseRadius
