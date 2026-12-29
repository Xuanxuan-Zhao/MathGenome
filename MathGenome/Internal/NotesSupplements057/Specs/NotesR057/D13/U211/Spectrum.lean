import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin

universe u v

def Specs.NotesR057.D13.U211.spectralBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : Type v} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (A : E →L[ℝ] E) (C α : ℝ),
    0 < C → 0 < α →
    (∀ t : ℝ, 0 ≤ t → ∀ x : E,
      ‖NormedSpace.exp (t • A) x‖ ≤ C * Real.exp (-α * t) * ‖x‖) →
    ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toLinAlgEquiv' ((LinearMap.toMatrix b b A.toLinearMap).map Complex.ofReal)) μ →
      μ.re ≤ -α
