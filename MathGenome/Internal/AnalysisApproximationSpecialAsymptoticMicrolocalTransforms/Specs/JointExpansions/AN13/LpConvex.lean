import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory
open scoped ENNReal

def Specs.JointExpansions.AN13.strictConvexSpaceLp : Prop :=
  ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (𝕜 : Type*) [RCLike 𝕜]
    {p : ℝ≥0∞} (hp : 1 < p) (_ : p < ∞),
    letI : Fact (1 ≤ p) := ⟨hp.le⟩
    StrictConvexSpace ℝ (Lp 𝕜 p μ)
