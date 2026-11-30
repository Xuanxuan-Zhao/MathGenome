import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FilteredSetRepresentatives
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryFunctorSupports

import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FilteredSetRepresentatives
open CategoryTheory CategoryTheory.Limits
open Specs.UniversalAlgebra.FinitaryFunctorSupports
open Specs.UniversalAlgebra
open Specs.UniversalAlgebra.FilteredSetRepresentatives
  (SameStageEqIff SimultaneousRepresentatives TupleLiftEqIff)

namespace UniversalAlgebra.FinitaryFunctorSupports

private noncomputable def finiteSubsetColimit.{u} (X : Type u) :
    IsColimit (finiteSubsetCocone X) := by
  classical
  refine Types.FilteredColimit.isColimitOf _ _ ?_ ?_
  · intro x
    exact ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, rfl⟩
  · intro S R s r h
    refine ⟨S ⊔ R, homOfLE le_sup_left, homOfLE le_sup_right, ?_⟩
    exact Subtype.ext h

private noncomputable def mappedFiniteSubsetColimit.{u} (T : Type u ⥤ Type u)
    [PreservesFilteredColimits T] (X : Type u) :
    IsColimit (T.mapCocone (finiteSubsetCocone X)) := by
  classical
  exact isColimitOfPreserves T (finiteSubsetColimit X)

theorem finite_subset_is_colimit_conditional.{u}
    (_representativeEq : FilteredSetRepresentatives.RepresentativeEqIff.{u, u, u})
    (_representativeExists : FilteredSetRepresentatives.RepresentativeExists.{u, u, u})
    (_sameStageEq : SameStageEqIff.{u, u, u})
    (_simultaneous : SimultaneousRepresentatives.{u, u, u, u, u})
    (_tupleLift : FilteredSetRepresentatives.TupleLift.{u, u, u, u})
    (_tupleEq : TupleLiftEqIff.{u, u, u, u}) :
    FiniteSubsetIsColimit.{u} :=
  fun X => ⟨finiteSubsetColimit X⟩

theorem representative_exists_conditional.{u}
    (_representativeEq : FilteredSetRepresentatives.RepresentativeEqIff.{u, u, u})
    (representativeExists : FilteredSetRepresentatives.RepresentativeExists.{u, u, u})
    (_sameStageEq : SameStageEqIff.{u, u, u})
    (_simultaneous : SimultaneousRepresentatives.{u, u, u, u, u})
    (_tupleLift : FilteredSetRepresentatives.TupleLift.{u, u, u, u})
    (_tupleEq : TupleLiftEqIff.{u, u, u, u}) :
    FinitaryFunctorSupports.RepresentativeExists.{u} := by
  classical
  intro T _ X x
  exact representativeExists (mappedFiniteSubsetColimit T X) x

theorem representative_eq_iff_conditional.{u}
    (representativeEq : FilteredSetRepresentatives.RepresentativeEqIff.{u, u, u})
    (_representativeExists : FilteredSetRepresentatives.RepresentativeExists.{u, u, u})
    (_sameStageEq : SameStageEqIff.{u, u, u})
    (_simultaneous : SimultaneousRepresentatives.{u, u, u, u, u})
    (_tupleLift : FilteredSetRepresentatives.TupleLift.{u, u, u, u})
    (_tupleEq : TupleLiftEqIff.{u, u, u, u}) :
    FinitaryFunctorSupports.RepresentativeEqIff.{u} := by
  classical
  intro T _ X S R s r
  have h := representativeEq (mappedFiniteSubsetColimit T X) s r
  constructor
  · intro heq
    obtain ⟨Q, f, g, hfg⟩ := h.mp heq
    exact ⟨Q, leOfHom f, leOfHom g, hfg⟩
  · rintro ⟨Q, hS, hR, hEq⟩
    exact h.mpr ⟨Q, homOfLE hS, homOfLE hR, hEq⟩

theorem tuple_lift_conditional.{u, a}
    (_representativeEq : FilteredSetRepresentatives.RepresentativeEqIff.{u, u, u})
    (_representativeExists : FilteredSetRepresentatives.RepresentativeExists.{u, u, u})
    (_sameStageEq : SameStageEqIff.{u, u, u})
    (_simultaneous : SimultaneousRepresentatives.{u, u, u, a, u})
    (tupleLift : FilteredSetRepresentatives.TupleLift.{u, u, u, a})
    (_tupleEq : TupleLiftEqIff.{u, u, u, a}) :
    FinitaryFunctorSupports.TupleLift.{u, a} := by
  classical
  intro T _ X A _ x
  exact tupleLift (mappedFiniteSubsetColimit T X) x

theorem enumerated_representative_conditional.{u}
    (_representativeEq : FilteredSetRepresentatives.RepresentativeEqIff.{u, u, u})
    (_representativeExists : FilteredSetRepresentatives.RepresentativeExists.{u, u, u})
    (_sameStageEq : SameStageEqIff.{u, u, u})
    (_simultaneous : SimultaneousRepresentatives.{u, u, u, u, u})
    (_tupleLift : FilteredSetRepresentatives.TupleLift.{u, u, u, u})
    (_tupleEq : TupleLiftEqIff.{u, u, u, u}) :
    EnumeratedRepresentative.{u} := by
  intro T X S s
  let e : (↥S : Type u) ⟶ ULift.{u} (Fin S.card) := ↾fun x => ⟨S.equivFin x⟩
  have h : e ≫ enumeratedInclusion S = inclusion S := by
    ext x
    change (S.equivFin.symm (S.equivFin x)).val = x.val
    rw [Equiv.symm_apply_apply]
  refine ⟨T.map e s, ?_⟩
  rw [← h, Functor.map_comp, types_comp_apply]

end UniversalAlgebra.FinitaryFunctorSupports

universe v8_closure_475dd8de226387f6_u0 v8_closure_475dd8de226387f6_u1
theorem _root_.«UniversalAlgebra».«FinitaryFunctorSupports».«enumerated_representative» : _root_.«Specs».«UniversalAlgebra».«FinitaryFunctorSupports».«EnumeratedRepresentative».{v8_closure_475dd8de226387f6_u0} :=
  @_root_.«UniversalAlgebra».«FinitaryFunctorSupports».«enumerated_representative_conditional».{v8_closure_475dd8de226387f6_u0} (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_exists».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«same_stage_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«simultaneous_representatives».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0})
theorem _root_.«UniversalAlgebra».«FinitaryFunctorSupports».«finite_subset_is_colimit» : _root_.«Specs».«UniversalAlgebra».«FinitaryFunctorSupports».«FiniteSubsetIsColimit».{v8_closure_475dd8de226387f6_u0} :=
  @_root_.«UniversalAlgebra».«FinitaryFunctorSupports».«finite_subset_is_colimit_conditional».{v8_closure_475dd8de226387f6_u0} (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_exists».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«same_stage_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«simultaneous_representatives».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0})
theorem _root_.«UniversalAlgebra».«FinitaryFunctorSupports».«representative_eq_iff» : _root_.«Specs».«UniversalAlgebra».«FinitaryFunctorSupports».«RepresentativeEqIff».{v8_closure_475dd8de226387f6_u0} :=
  @_root_.«UniversalAlgebra».«FinitaryFunctorSupports».«representative_eq_iff_conditional».{v8_closure_475dd8de226387f6_u0} (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_exists».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«same_stage_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«simultaneous_representatives».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0})
theorem _root_.«UniversalAlgebra».«FinitaryFunctorSupports».«representative_exists» : _root_.«Specs».«UniversalAlgebra».«FinitaryFunctorSupports».«RepresentativeExists».{v8_closure_475dd8de226387f6_u0} :=
  @_root_.«UniversalAlgebra».«FinitaryFunctorSupports».«representative_exists_conditional».{v8_closure_475dd8de226387f6_u0} (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_exists».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«same_stage_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«simultaneous_representatives».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0})
theorem _root_.«UniversalAlgebra».«FinitaryFunctorSupports».«tuple_lift» : _root_.«Specs».«UniversalAlgebra».«FinitaryFunctorSupports».«TupleLift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u1} :=
  @_root_.«UniversalAlgebra».«FinitaryFunctorSupports».«tuple_lift_conditional».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u1} (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«representative_exists».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«same_stage_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«simultaneous_representatives».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u1, v8_closure_475dd8de226387f6_u0}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u1}) (@_root_.«UniversalAlgebra».«FilteredSetRepresentatives».«tuple_lift_eq_iff».{v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u0, v8_closure_475dd8de226387f6_u1})
