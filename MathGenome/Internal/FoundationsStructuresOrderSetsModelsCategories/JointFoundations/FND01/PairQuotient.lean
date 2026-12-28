import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PairQuotient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PairField

namespace JointFoundations.FND01.PairQuotient
open Polynomial AdjoinRoot PairQuotientSpecs
noncomputable section
variable (F : Type*) [Field F]

def forward : AdjoinRoot (modulus F) →ₐ[F] Pair F :=
  liftAlgHom (modulus F) (Algebra.ofId F (Pair F)) (Pair.i F) (by
    change aeval (Pair.i F) (modulus F) = 0
    simp [modulus, PairField.i_sq])

theorem forward_root : forward F (root (modulus F)) = Pair.i F :=
  liftAlgHom_root _ _ _ _

def backward : Pair F →ₐ[F] AdjoinRoot (modulus F) :=
  QuadraticAlgebra.lift ⟨root (modulus F), by
    have h : aeval (root (modulus F)) (modulus F) = 0 := by
      rw [aeval_eq, mk_self]
    rw [show modulus F = X ^ 2 + 1 from rfl, map_add, map_pow, aeval_X, map_one] at h
    simpa [sq] using eq_neg_of_add_eq_zero_left h⟩

theorem backward_i : backward F (Pair.i F) = root (modulus F) := by
  simp [backward, Pair.i]

/-- Evaluation and the inverse sending a pair to its linear representative. -/
def comparison : AdjoinRoot (modulus F) ≃ₐ[F] Pair F :=
  AlgEquiv.ofAlgHom (forward F) (backward F)
    (QuadraticAlgebra.algHom_ext (by
      change forward F (backward F (Pair.i F)) = Pair.i F
      rw [backward_i, forward_root]))
    (AdjoinRoot.algHom_ext (by
      change backward F (forward F (root (modulus F))) = root (modulus F)
      rw [forward_root, backward_i]))

theorem comparison_root : comparison F (root (modulus F)) = Pair.i F := forward_root F

theorem uniqueComparison : PairQuotientSpecs.uniqueComparison := by
  intro K _
  refine ⟨comparison K, comparison_root K, fun e he => ?_⟩
  have h : e.toAlgHom = (comparison K).toAlgHom :=
    AdjoinRoot.algHom_ext (he.trans (comparison_root K).symm)
  exact AlgEquiv.ext fun z => DFunLike.congr_fun h z

theorem apply_mk (e : AdjoinRoot (modulus F) ≃ₐ[F] Pair F)
    (he : e (root (modulus F)) = Pair.i F) (p : F[X]) :
    e (mk (modulus F) p) = aeval (Pair.i F) p := by
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, he]

theorem evaluation : PairQuotientSpecs.evaluation := by
  intro K _
  refine ⟨?_, ?_, apply_mk K⟩
  · intro z
    refine ⟨C z.re + C z.im * X, ?_⟩
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, PairField.compose_coords]
  · intro p
    rw [← apply_mk K (comparison K) (comparison_root K), ← AdjoinRoot.mk_eq_zero]
    exact map_eq_zero_iff _ (comparison K).injective

theorem conjugation : PairQuotientSpecs.conjugation := by
  intro K _ e he
  let s := (e.trans (Pair.conj K)).trans e.symm
  have hs (z) : e (s z) = Pair.conj K (e z) := e.apply_symm_apply _
  refine ⟨s, ?_, ?_, hs⟩
  · intro z
    apply e.injective
    rw [hs, hs]
    exact (PairField.conjugation K).1 _
  · intro p
    have hi : Pair.conj K (Pair.i K) = -Pair.i K := by
      change star (Pair.i K) = _
      apply QuadraticAlgebra.ext <;> simp [Pair.i]
    apply e.injective
    rw [hs, apply_mk K e he, apply_mk K e he, aeval_comp,
      map_neg, aeval_X, ← aeval_algHom_apply, hi]

end
end JointFoundations.FND01.PairQuotient
