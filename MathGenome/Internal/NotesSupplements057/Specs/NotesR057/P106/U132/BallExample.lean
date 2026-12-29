import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Ch04.PerturbationModels
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section
open VariationalNotes.ConvexAnalysis.Specs VariationalNotes.Ch04.Specs
open scoped Topology

namespace NotesR057.P106.U132

/-- R057-P1-06-132. The perturbation ignores the decision variable. -/
def ballPerturbation (z : ℝ × ℝ) : WithTop ℝ :=
  indicator {u : ℝ | |u| ≤ 1} z.2

/-- R057-P1-06-132. Local representability without global finiteness. -/
def Specs.ballExample : Prop :=
  Proper ballPerturbation ∧ IsConvex ballPerturbation ∧
  (∀ u, marginal ballPerturbation u = if |u| ≤ 1 then 0 else ⊤) ∧
  (∀ u, marginal ballPerturbation u ≠ ⊥) ∧
  marginal ballPerturbation 0 = 0 ∧
  (∀ᶠ u in 𝓝 (0 : ℝ), marginal ballPerturbation u = ((0 : ℝ) : EReal)) ∧
  HasFDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) 0 ∧
  ¬ ∃ f : ℝ → ℝ, ∀ u, marginal ballPerturbation u = (f u : EReal)

end NotesR057.P106.U132
