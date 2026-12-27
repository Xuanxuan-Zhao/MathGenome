import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u

def Specs.JointAnalysis.AN08.isCompact_convexHull : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E}, IsCompact s → IsCompact (convexHull ℝ s)
