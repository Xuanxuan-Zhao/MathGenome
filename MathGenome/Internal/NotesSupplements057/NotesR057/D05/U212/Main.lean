import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U212.Main
import MathGenome.Internal.D05.M10.InvariantFactors
import MathGenome.Internal.D05.M10.InvariantFactorComputation.MinorIdeals
import MathGenome.Internal.D05.M09.Existence
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! R057-D05-212. The minors argument works even for the empty matrix. -/
namespace NotesR057.D05.U212
open Matrix Polynomial
open Specs.D05.M09.Existence Specs.D05.M10.InvariantFactors
open D05.M10.InvariantFactorComputation

theorem transpose_invariants : Specs.NotesR057.D05.U212.transpose_invariants := by
  intro K _ n A
  have hi (k : ℕ) : minorIdeal Aᵀ.charmatrix k = minorIdeal A.charmatrix k := by
    rw [Matrix.charmatrix_transpose, MinorIdeals.minorIdeal_transpose]
  have hg (k : ℕ) := MinorIdeals.minorGcd_eq_of_ideal_eq k (hi k)
  refine ⟨fun k => ⟨hi k, hg k⟩, ?_⟩
  unfold matrixFactors
  simp only [hg]

theorem similar_transpose : Specs.NotesR057.D05.U212.similar_transpose := by
  intro K _ n A
  obtain ⟨P, hP⟩ := (D05.M10.InvariantFactors.similarity_iff A Aᵀ).mpr
    (transpose_invariants A).2.symm
  refine ⟨P, P.isUnit, ?_⟩
  rw [Matrix.coe_units_inv] at hP
  exact hP.symm

theorem similar_transpose_finite : Specs.NotesR057.D05.U212.similar_transpose_finite := by
  intro K ι _ _ _ A
  let e := Matrix.reindexAlgEquiv K K (Fintype.equivFin ι)
  obtain ⟨P, hu, hp⟩ := similar_transpose (e A)
  refine ⟨e.symm P, hu.map e.symm, ?_⟩
  have hinv : (e.symm P)⁻¹ = e.symm (P⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul, Matrix.nonsing_inv_mul _ (P.isUnit_iff_isUnit_det.mp hu), map_one]
  have ht : e Aᵀ = (e A)ᵀ := rfl
  apply e.injective
  rw [ht, hp, hinv, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]

theorem quarter_turn : Specs.NotesR057.D05.U212.quarter_turn := by
  have hc : rotation.charpoly = (X : ℝ[X]) ^ 2 + 1 :=
    D05.M09.Existence.rotation_charpoly
  have hn (x : ℝ) : rotation.charpoly.eval x ≠ 0 := by
    rw [hc, eval_add, eval_pow, eval_X, eval_one]
    exact (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one).ne'
  refine ⟨hc, hn, ?_, similar_transpose rotation⟩
  intro hs
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    decide)
  exact hn x hx

end NotesR057.D05.U212
