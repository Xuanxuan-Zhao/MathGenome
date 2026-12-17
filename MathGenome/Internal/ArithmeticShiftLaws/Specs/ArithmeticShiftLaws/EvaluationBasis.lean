import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ArithmeticShiftLaws.Specs
universe u v

/-- Independent functions admit an invertible square matrix of values at distinct points. -/
def exists_invertible_evaluation_type : Prop :=
  ∀ {X : Type u} {n : ℕ} (f : Fin n → X → ℂ),
    LinearIndependent ℂ f →
    ∃ x : Fin n ↪ X, (Matrix.of (fun i j ↦ f j (x i))).det ≠ 0

/-- Uniform rank bounds on finite restriction matrices bound the dimension of the full span. -/
def rank_span_le_of_finite_evaluations_type : Prop :=
  ∀ {I : Type u} {X : Type v} (f : I → X → ℂ) (r : ℕ),
    (∀ (m n : ℕ) (a : Fin m → I) (x : Fin n → X),
      (Matrix.of (fun i j ↦ f (a i) (x j))).rank ≤ r) →
    Module.rank ℂ (Submodule.span ℂ (Set.range f)) ≤ (r : Cardinal)

/-- A finite matrix has a nonsingular minor of size equal to its rank. -/
def exists_rank_minor_type : Prop :=
  ∀ {I : Type u} {J : Type v} [Fintype I] [Fintype J] (A : Matrix I J ℂ),
    ∃ (i : Fin A.rank ↪ I) (j : Fin A.rank ↪ J), (A.submatrix i j).det ≠ 0

end ArithmeticShiftLaws.Specs
