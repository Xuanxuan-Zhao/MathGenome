import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BinConcentration
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators ENNReal InnerProductSpace
open Matrix (vecMul mulVec)

namespace ArithmeticShiftLaws.MaxDetScaleSpec

open BalancedColour.Specs BinExperimentSpec BandDetectionSpec

noncomputable section

abbrev Row (d : ℕ) := EuclideanSpace ℝ (Fin d)

def SpansAfterDeletion {d : ℕ} (P : Finset ℕ) (labels : ℕ → Row d) (H : ℝ) : Prop :=
  ∀ J : Finset ℕ, J ⊆ P → bandMass J ≤ H →
    Submodule.span ℝ (Set.range fun p : (P \ J : Finset ℕ) => labels p.val) = ⊤

def rowSet {d : ℕ} (P : Finset ℕ) (labels : ℕ → Row d) (H : ℝ) : Set (Row d) :=
  {u | ∃ (c : ℝ) (J : Finset ℕ), |c| ≤ 1 ∧ J ⊆ P ∧ bandMass J ≤ H ∧
    (∑ p ∈ P \ J, |⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / (p : ℝ)) ≤ 1}

def rowOf {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Row d :=
  WithLp.toLp 2 (B i)

def rowMul {d : ℕ} (v : Row d) (B : Matrix (Fin d) (Fin d) ℝ) : Row d :=
  WithLp.toLp 2 (vecMul (fun j => v j) B)

def matrixMul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x : Row d) : Row d :=
  WithLp.toLp 2 (mulVec B (fun j => x j))

def IsMaxDet {d : ℕ} (U : Set (Row d)) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, rowOf B i ∈ U) ∧
  (∀ B' : Matrix (Fin d) (Fin d) ℝ, (∀ i, rowOf B' i ∈ U) → |B'.det| ≤ |B.det|)

def ExcludesScaledRows {d : ℕ} (U : Set (Row d)) (B : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ v : Row d, ‖v‖ = 1 → (2 * Real.sqrt (d : ℝ)) • rowMul v B ∉ U

def rowSetGeometryStatement : Prop :=
  ∀ (d : ℕ) (P : Finset ℕ) (labels : ℕ → Row d) (H : ℝ),
    (∀ p ∈ P, p.Prime) → 0 ≤ H → SpansAfterDeletion P labels H →
    IsCompact (rowSet P labels H) ∧ 0 ∈ interior (rowSet P labels H)

def maxDetStatement : Prop :=
  ∀ (d : ℕ) (U : Set (Row d)), 0 < d → IsCompact U → 0 ∈ interior U →
    (∃ B : Matrix (Fin d) (Fin d) ℝ, IsMaxDet U B) ∧
      ∀ B : Matrix (Fin d) (Fin d) ℝ, IsMaxDet U B → B.det ≠ 0 ∧ ExcludesScaledRows U B

def spreadStatement : Prop :=
  ∀ (d k : ℕ), 0 < d → 0 < k →
    ∃ (A : ℝ) (K : ℝ → ℝ), 0 < A ∧ (∀ T, 0 < K T) ∧
      ∀ (α R δ : ℝ), 0 < α → α < 1 / 4 → 0 < δ →
      ∀ (w : ℝ → ℝ), IsBinWindow w →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∃ η : ℝ, η = (2 * Real.sqrt (d : ℝ) * C)⁻¹ ∧ 0 < η ∧
        ∀ (N : ℕ), N₀ ≤ N → ∀ (D : Finset ℕ),
          (∀ p ∈ D, p.Prime ∧ p ≤ N) → bandMass D ≤ R →
          ∀ (labels : ℕ → Row d),
            let P := primePool N α D
            let a (p : P) (j : Fin d) := labels p.val j
            ∀ H : ℝ, C < H → SpansAfterDeletion P labels H →
              let U := rowSet P labels H
              (∃ colour : P → Fin k, IsBalanced a colour A K) ∧
              (∃ B : Matrix (Fin d) (Fin d) ℝ, IsMaxDet U B) ∧
              ∀ (B : Matrix (Fin d) (Fin d) ℝ), IsMaxDet U B →
                B.det ≠ 0 ∧ ExcludesScaledRows U B ∧
                ∀ (colour : P → Fin k), IsBalanced a colour A K →
                  ∀ (i : Fin k) (v : Row d), ‖v‖ = 1 →
                    let F := primeContribution P labels
                    (∑' q : ℕ × ℤ × ℕ,
                      if |⟪v, matrixMul B (F q.2.2 - F q.1)⟫_ℝ| ≤ η then
                        binJoint (colourPrimes colour i) w q.1 q.2.1 q.2.2 else 0) <
                      ENNReal.ofReal δ

abbrev SpansAfterDeletionType := type_of% @SpansAfterDeletion
abbrev rowSetType := type_of% @rowSet
abbrev rowOfType := type_of% @rowOf
abbrev rowMulType := type_of% @rowMul
abbrev matrixMulType := type_of% @matrixMul
abbrev IsMaxDetType := type_of% @IsMaxDet
abbrev ExcludesScaledRowsType := type_of% @ExcludesScaledRows

end
end ArithmeticShiftLaws.MaxDetScaleSpec
