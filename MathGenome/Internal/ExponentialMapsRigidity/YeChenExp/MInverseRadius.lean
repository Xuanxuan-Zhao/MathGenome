import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp

noncomputable section

open Function
open scoped ENNReal

namespace YeChenExp

/-- A univalent inverse of the time-`j` iterate on the disk of radius `r`
centered at the image of `x`, taking that center back to `x`. -/
def IsMarkedInverseBranch (c : ℂ) (j : ℕ) (x : ℂ) (r : ℝ) (g : ℂ → ℂ) : Prop :=
  let F := (f c)^[j]
  let U := disk (F x) r
  UnivalentOn U g ∧ Set.RightInvOn g F U ∧ g (F x) = x

/-- The supremum of the positive radii of disks admitting a marked inverse branch. -/
def inverseRadius (c : ℂ) (j : ℕ) (x : ℂ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {r : ℝ | 0 < r ∧ ∃ g, IsMarkedInverseBranch c j x r g})

/-- The inverse radius capped at one. -/
def truncatedInverseRadius (c : ℂ) (j : ℕ) (x : ℂ) : ℝ≥0∞ :=
  min 1 (inverseRadius c j x)

end YeChenExp
