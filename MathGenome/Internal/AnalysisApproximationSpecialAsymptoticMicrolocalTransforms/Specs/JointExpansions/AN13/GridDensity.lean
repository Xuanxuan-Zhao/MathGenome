import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
namespace JointExpansions.AN13.Grid

/-- The level J step space, using a common a.e. exceptional set for all cells. -/
def levelSteps (d J : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Lp 𝕜 2 (domainMeasure d)) :=
  {f | ∃ c : Cube d → 𝕜, ∀ᵐ x ∂domainMeasure d,
    ∀ q ∈ fullGrid d J, x ∈ box q → f x = c q}

def Expected.gridDensity : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜], Dense (⋃ J : ℕ, levelSteps d J 𝕜)

end JointExpansions.AN13.Grid
