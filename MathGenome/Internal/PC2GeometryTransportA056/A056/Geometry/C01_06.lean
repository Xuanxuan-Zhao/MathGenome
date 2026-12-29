import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_06
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.FiniteConesFarkas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Order.Group.PosPart

universe u v
namespace A056.Geometry
open Matrix

theorem farkas_equality {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    Xor (∃ x : n → ℝ, 0 ≤ x ∧ A.mulVec x = b)
      (∃ y : m → ℝ, 0 ≤ A.transpose.mulVec y ∧ dotProduct b y < 0) :=
  VariationalNotes.ConvexGeometry.farkas_alternative A b

theorem farkas_inequality {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    Xor (∃ x : n → ℝ, A.mulVec x ≤ b)
      (∃ y : m → ℝ, 0 ≤ y ∧ A.transpose.mulVec y = 0 ∧ dotProduct b y < 0) := by
  classical
  let B : Matrix m ((n ⊕ n) ⊕ m) ℝ := fromCols (fromCols A (-A)) 1
  have primal : (∃ z, 0 ≤ z ∧ B.mulVec z = b) ↔ ∃ x, A.mulVec x ≤ b := by
    constructor
    · rintro ⟨z, hz, he⟩
      unfold B at he
      rw [fromCols_mulVec, fromCols_mulVec, neg_mulVec,
        one_mulVec, ← sub_eq_add_neg, ← mulVec_sub] at he
      rw [← he]
      refine ⟨(z ∘ Sum.inl) ∘ Sum.inl - (z ∘ Sum.inl) ∘ Sum.inr, ?_⟩
      exact le_add_of_nonneg_right (show 0 ≤ z ∘ Sum.inr from fun i => hz (.inr i))
    · rintro ⟨x, hx⟩
      refine ⟨Sum.elim (Sum.elim x⁺ x⁻) (b - A.mulVec x), ?_, ?_⟩
      · rintro ((i | i) | i)
        · exact posPart_nonneg x i
        · exact negPart_nonneg x i
        · exact sub_nonneg.mpr hx i
      · unfold B
        rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, neg_mulVec,
          one_mulVec, ← sub_eq_add_neg, ← mulVec_sub, posPart_sub_negPart, add_sub_cancel]
  have dual (y : m → ℝ) : 0 ≤ B.transpose.mulVec y ↔
      0 ≤ y ∧ A.transpose.mulVec y = 0 := by
    unfold B
    rw [transpose_fromCols, transpose_fromCols, transpose_neg, transpose_one,
      fromRows_mulVec, fromRows_mulVec, neg_mulVec, one_mulVec]
    constructor
    · intro h
      exact ⟨fun i => h (.inr i), le_antisymm
        (neg_nonneg.mp (show 0 ≤ -(A.transpose.mulVec y) from fun i => h (.inl (.inr i))))
        (fun i => h (.inl (.inl i)))⟩
    · rintro ⟨hy, he⟩
      rw [he, neg_zero]
      rintro ((i | i) | i)
      · exact le_rfl
      · exact le_rfl
      · exact hy i
  have h := farkas_equality B b
  simp only [primal, dual, and_assoc] at h
  exact h

end A056.Geometry
