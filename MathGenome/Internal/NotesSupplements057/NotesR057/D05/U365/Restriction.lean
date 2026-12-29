import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Restriction
import MathGenome.Internal.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. Restriction commutes with each signed shuffle summand. -/
namespace NotesR057.D05.U365
open D05.M15.ExteriorPairing.AlternatingForms

theorem restrict_shuffle : Specs.NotesR057.D05.U365.restrict_shuffle := by
  intro K V _ _ _ S p q B C
  apply AlternatingMap.ext
  intro x
  rw [AlternatingMap.compLinearMap_apply, shuffle_formula p q B C,
    shuffle_formula p q (B.compLinearMap S.subtype) (C.compLinearMap S.subtype)]
  apply Finset.sum_congr rfl
  intro σ _
  rfl

theorem restrict_finCongr : Specs.NotesR057.D05.U365.restrict_finCongr := by
  intro K V _ _ _ S p q h B
  apply AlternatingMap.ext
  intro x
  rfl

theorem restrict_smul : Specs.NotesR057.D05.U365.restrict_smul := by
  intro K V _ _ _ S p a B
  apply AlternatingMap.ext
  intro x
  rfl

theorem ext_of_finite_restrictions : Specs.NotesR057.D05.U365.ext_of_finite_restrictions := by
  intro K V _ _ _ n B C h
  apply AlternatingMap.ext
  intro x
  -- For the empty tuple this span is the zero subspace.
  let S := Submodule.span K (Set.range x)
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range x)
  let y : Fin n → S := fun i => ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  exact DFunLike.congr_fun (h S) y

end NotesR057.D05.U365
