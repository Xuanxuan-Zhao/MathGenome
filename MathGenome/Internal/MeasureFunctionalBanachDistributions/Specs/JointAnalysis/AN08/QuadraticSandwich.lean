import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Mul

namespace JointAnalysis.AN08.QuadraticSandwichSpec

abbrev symmetric (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := rfl
  add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
  smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c

def sandwichType : Prop :=
  ∀ (n : ℕ) (p : Seminorm ℝ (Fin n → ℝ)) (D : ℝ), 1 ≤ D →
    (∀ x y : List (Fin n → ℝ),
      (y.map fun v => Matrix.vecMulVec v v).sum =
        (x.map fun v => Matrix.vecMulVec v v).sum →
      (y.map fun v => (p v)^2).sum ≤ D^2 * (x.map fun v => (p v)^2).sum) →
    ∃ L : symmetric n →ₗ[ℝ] ℝ, ∀ x : Fin n → ℝ,
      let A : symmetric n := ⟨Matrix.vecMulVec x x, by
        show (Matrix.vecMulVec x x).IsSymm
        ext i j
        exact mul_comm _ _⟩
      (p x)^2 ≤ L A ∧ L A ≤ D^2 * (p x)^2

end JointAnalysis.AN08.QuadraticSandwichSpec
