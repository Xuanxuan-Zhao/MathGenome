import Mathlib.Analysis.Complex.SqrtDeriv

open Filter Topology Metric

namespace Specs.NotesR057.D12.U034

/-- R057-D12-034. The normalized branch and the obstruction to any local extension. -/
def boundaryExample : Prop :=
  let f : ℂ → ℂ := fun z => Complex.sqrt (1 - z)
  (∀ z, f z ^ 2 = 1 - z) ∧ f 0 = 1 ∧
  (IsOpen (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f z) ∧
  ContinuousOn f (closedBall 0 1) ∧
  ¬ DifferentiableAt ℂ f 1 ∧
  ∀ g : ℂ → ℂ, g =ᶠ[𝓝[ball 0 1] 1] f → ¬ DifferentiableAt ℂ g 1

end Specs.NotesR057.D12.U034
