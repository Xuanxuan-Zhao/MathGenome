import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.IntegerCongruences
import Batteries.Tactic.OpenPrivate

universe s u

namespace UniversalAlgebra

open private ker_eq_bot_iff_injective from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.QuotientCoordinates

/-- The two projection kernels of a nontrivial product decomposition would give a
binary meet equal to the diagonal with neither kernel equal to the diagonal. -/
private theorem directlyIndecomposable_of_bot_infIrred {S : Signature.{s}} {A : Type u}
    [Nontrivial A] {M : Algebra S A} (h : InfIrred (⊥ : Congruence M)) :
    M.IsDirectlyIndecomposable := by
  refine ⟨inferInstance, ?_⟩
  intro B C _ _ N P
  rintro ⟨e⟩
  let f : Hom M N :=
    ⟨fun a => (e a).1, fun σ a => congrArg Prod.fst (e.map_op' σ a)⟩
  let g : Hom M P :=
    ⟨fun a => (e a).2, fun σ a => congrArg Prod.snd (e.map_op' σ a)⟩
  have hmeet : f.ker ⊓ g.ker = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro a b hab
    obtain ⟨hf, hg⟩ := (Congruence.inf_rel_iff f.ker g.ker a b).1 hab
    exact (Congruence.bot_rel_iff a b).2 (e.toEquiv.injective (Prod.ext hf hg))
  obtain ⟨b, b', hbb'⟩ := exists_pair_ne B
  obtain ⟨c, c', hcc'⟩ := exists_pair_ne C
  have hf (p : B × C) : f (e.toEquiv.symm p) = p.1 :=
    congrArg Prod.fst (e.toEquiv.apply_symm_apply p)
  have hg (p : B × C) : g (e.toEquiv.symm p) = p.2 :=
    congrArg Prod.snd (e.toEquiv.apply_symm_apply p)
  rcases h.2 hmeet with hker | hker
  · have heq := (ker_eq_bot_iff_injective f).1 hker ((hf (b, c)).trans (hf (b, c')).symm)
    exact hcc' (congrArg Prod.snd (e.toEquiv.symm.injective heq))
  · have heq := (ker_eq_bot_iff_injective g).1 hker ((hg (b, c)).trans (hg (b', c)).symm)
    exact hbb' (congrArg Prod.fst (e.toEquiv.symm.injective heq))

/-- The additive integers are directly indecomposable and fail subdirect irreducibility. -/
theorem integer_directlyIndecomposable_not_subdirectlyIrreducible :
    integerGroupAlgebra.{s}.IsDirectlyIndecomposable ∧
      ¬integerGroupAlgebra.{s}.IsSubdirectlyIrreducible :=
  ⟨directlyIndecomposable_of_bot_infIrred integer_bot_infIrred,
    integer_not_subdirectlyIrreducible⟩

end UniversalAlgebra
