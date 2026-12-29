import MathGenome.Internal.Specs.D05.M04.Similarity
import MathGenome.Internal.Specs.D05.M09.Existence
import MathGenome.Internal.Specs.D05.M10.InvariantFactors
import Mathlib.Algebra.Polynomial.Splits

/-! R057-D05-212. Similarity to the transpose over the original field. -/
namespace Specs.NotesR057.D05.U212
open Matrix Polynomial
open Specs.D05.M04.Similarity Specs.D05.M09.Existence Specs.D05.M10.InvariantFactors
open D05.M10.InvariantFactorComputation

def transpose_invariants : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    (∀ k, minorIdeal Aᵀ.charmatrix k = minorIdeal A.charmatrix k ∧
      minorGcd Aᵀ.charmatrix k = minorGcd A.charmatrix k) ∧
    matrixFactors Aᵀ = matrixFactors A

def similar_transpose : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
    similar_value A Aᵀ

def similar_transpose_finite : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K),
    ∃ P : Matrix ι ι K, IsUnit P ∧ Aᵀ = P⁻¹ * A * P

def quarter_turn : Prop :=
  rotation.charpoly = (X : ℝ[X]) ^ 2 + 1 ∧
  (∀ x : ℝ, rotation.charpoly.eval x ≠ 0) ∧
  ¬ rotation.charpoly.Splits ∧ similar_value rotation rotationᵀ

end Specs.NotesR057.D05.U212
