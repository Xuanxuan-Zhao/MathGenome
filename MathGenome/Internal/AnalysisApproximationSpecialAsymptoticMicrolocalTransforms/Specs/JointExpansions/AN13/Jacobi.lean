import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Polynomial

namespace Specs.JointExpansions.AN13

/-- The Jacobi weight extended by zero. The orthogonality results use α, β > -1. -/
def jacobiWeight (α β x : ℝ) : ℝ :=
  if -1 < x ∧ x < 1 then (1 - x) ^ α * (1 + x) ^ β else 0

/-- The expression differentiated in Rodrigues' formula on the open interval. -/
def jacobiRodriguesInput (α β : ℝ) (n : ℕ) : ℝ → ℝ :=
  jacobiWeight (n + α) (n + β)

/-- Falling product divided by j!, including the empty product for j = 0. -/
def realBinom (a : ℝ) (j : ℕ) : ℝ :=
  (∏ k ∈ Finset.range j, (a - k)) / (j.factorial : ℝ)

/-- AN14's finite expansion in the AN13 normalization. -/
def jacobi (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C (((2 : ℝ) ^ n)⁻¹) *
    ∑ j ∈ Finset.range (n + 1),
      C (realBinom (n + α) j * realBinom (n + β) (n - j)) *
        (X - 1) ^ (n - j) * (X + 1) ^ j

/-- Legendre specialization of the Jacobi family. -/
def legendre : ℕ → ℝ[X] := jacobi 0 0

end Specs.JointExpansions.AN13

namespace Specs.JointExpansions.AN13

def jacobiWeightType : Type := ℝ → ℝ → ℝ → ℝ
def jacobiRodriguesInputType : Type := ℝ → ℝ → ℕ → ℝ → ℝ
def realBinomType : Type := ℝ → ℕ → ℝ
def jacobiType : Type := ℝ → ℝ → ℕ → ℝ[X]
def legendreType : Type := ℕ → ℝ[X]

end Specs.JointExpansions.AN13
