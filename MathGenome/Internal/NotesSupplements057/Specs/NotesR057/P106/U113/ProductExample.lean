import Mathlib.Analysis.LocallyConvex.WithSeminorms

namespace NotesR057.P106.U113.Specs

/-- R057-P1-06-113. The product topology on infinitely many real lines
is Hausdorff and locally convex but cannot come from a single seminorm. -/
def productExample : Prop :=
  ∀ (ι : Type*) [Infinite ι],
    T2Space (ι → ℝ) ∧ IsTopologicalAddGroup (ι → ℝ) ∧
    ContinuousSMul ℝ (ι → ℝ) ∧ LocallyConvexSpace ℝ (ι → ℝ) ∧
    ¬ IsNormableSpace ℝ (ι → ℝ)

end NotesR057.P106.U113.Specs
