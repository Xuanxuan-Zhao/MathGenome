import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.ClosureAutomorphism
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.SimpleRoot
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D03_02
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Data.Rat.Lemmas

open Polynomial IntermediateField

namespace JointFoundations.FND01

theorem irreducibleXSqSubTwo : Irreducible (X ^ 2 - 2 : ℚ[X]) := by
  rw [← map_ofNat (C : ℚ →+* ℚ[X]) 2, X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
  intro b hb
  exact (Nat.prime_iff.mp Nat.prime_two).not_isSquare
    (Rat.isSquare_ofNat_iff.mp ⟨b, by rw [← sq, hb]⟩)

theorem closureAutomorphism :
    ∃ (a : AlgebraicClosure ℚ) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      a ^ 2 = 2 ∧ -a ≠ a ∧ σ a = -a ∧ σ ≠ 1 := by
  let K := AlgebraicClosure ℚ
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) zero_lt_two
  have hne : -a ≠ a := by
    intro h
    rw [CharZero.neg_eq_self_iff.mp h, zero_pow two_ne_zero] at ha
    exact two_ne_zero ha.symm
  have hm : minpoly ℚ a = X ^ 2 - 2 := by
    symm
    apply minpoly.eq_of_irreducible_of_monic irreducibleXSqSubTwo
    · rw [map_sub, map_pow, aeval_X, ha, map_ofNat, sub_self]
    · simpa only [map_ofNat] using (monic_X_pow_sub_C (2 : ℚ) (show (2 : ℕ) ≠ 0 by decide))
  obtain ⟨j, ⟨_, hj⟩, _⟩ := simpleEmbedding _ a
    (Algebra.IsAlgebraic.isAlgebraic a) hm (algebraMap ℚ K) (-a)
    (by simp [IsRoot, ha])
  obtain ⟨f, hf⟩ := extendIntermediateEmbedding ℚ⟮a⟯ j
  let g : K →ₐ[ℚ] K := { f with commutes' := fun q => by simp }
  let σ := AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g)
  have hs : σ a = -a := (hf (AdjoinSimple.gen ℚ a)).trans hj
  refine ⟨a, σ, ha, hne, hs, fun h => hne ?_⟩
  rw [← hs, h]
  rfl

end JointFoundations.FND01
