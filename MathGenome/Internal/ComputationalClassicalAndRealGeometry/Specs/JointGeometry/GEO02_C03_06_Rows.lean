import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace JointGeometry.MultiplicationRows

open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {I : Ideal (MvPolynomial (Fin n) K)}

/-- Column j records the coordinates of the class of X i times basis element j. -/
noncomputable def coordinateMatrix (b : Module.Basis ι K (MvPolynomial (Fin n) K ⧸ I))
    (i : Fin n) : Matrix ι ι K :=
  Algebra.leftMulMatrix b (Ideal.Quotient.mk I (MvPolynomial.X i))

namespace Specs

def coordinateMatricesCommute : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial (Fin n) K)}
    (b : Module.Basis ι K (MvPolynomial (Fin n) K ⧸ I)) (i j : Fin n),
    Commute (coordinateMatrix b i) (coordinateMatrix b j)

def solutionIffEigenrow : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal (MvPolynomial (Fin n) K)}
    (b : Module.Basis ι K (MvPolynomial (Fin n) K ⧸ I)) (a : Fin n → AlgebraicClosure K),
    (∀ f ∈ I, MvPolynomial.aeval a f = 0) ↔
      ∃ row : ι → AlgebraicClosure K, row ≠ 0 ∧
        ∀ i : Fin n, row ᵥ* (coordinateMatrix b i).map (algebraMap K (AlgebraicClosure K)) =
          a i • row

end Specs

end JointGeometry.MultiplicationRows
