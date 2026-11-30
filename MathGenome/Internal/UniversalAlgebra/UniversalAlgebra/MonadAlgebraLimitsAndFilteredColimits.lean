import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LocallyFinitelyPresentableLimits
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.MonadAlgebraLimitsAndFilteredColimits
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FreeMonadAlgebra

import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.LocallyFinitelyPresentableLimits
/-! The limits and filtered colimits part of Auxiliary Result S04. -/

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

theorem forget_createsLimitsOfSize_conditional
    (_baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.forget_createsLimitsOfSize.{w, v, u} := by
  intro C _ T
  exact ⟨Monad.forgetCreatesLimits⟩

theorem hasLimitsOfSize_monadAlgebra_conditional
    (baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.hasLimitsOfSize_monadAlgebra.{w, v, u} := by
  intro C _ _ T
  let : HasLimitsOfSize.{w, w} C := baseLimits C
  exact hasLimits_of_hasLimits_createsLimits T.forget

theorem forget_createsFilteredColimitsOfShape_conditional
    (_baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.forget_createsFilteredColimitsOfShape.{w, v, u} := by
  intro C _ T _ J _ _
  exact ⟨Monad.forgetCreatesColimitsOfShape⟩

theorem hasFilteredColimitsOfSize_monadAlgebra_conditional
    (_baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.hasFilteredColimitsOfSize_monadAlgebra.{w, v, u} := by
  intro C _ _ T _
  refine ⟨fun J _ _ => ?_⟩
  exact hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape T.forget

theorem forget_preservesFilteredColimitsOfSize_conditional
    (_baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.forget_preservesFilteredColimitsOfSize.{w, v, u} := by
  intro C _ _ T _
  refine ⟨fun J _ _ => ?_⟩
  exact preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape T.forget

theorem forget_map_isKernelPair_conditional
    (_baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.forget_map_isKernelPair.{w, v, u} := by
  intro C _ _ T R A B f r s h
  exact T.forget.map_isPullback h

theorem isFinitelyPresentable_freeObj_conditional
    (baseLimits : Specs.UniversalAlgebra.hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w, v, u}) :
    Specs.UniversalAlgebra.isFinitelyPresentable_freeObj.{w, v, u} := by
  intro C _ _ T _ P _
  let : PreservesFilteredColimitsOfSize.{w, w} T.forget :=
    forget_preservesFilteredColimitsOfSize_conditional baseLimits T
  let homIso : coyoneda.obj (op (T.free.obj P)) ≅ T.forget ⋙ coyoneda.obj (op P) :=
    NatIso.ofComponents (fun A => (FreeMonadAlgebra.homEquiv T P A).toIso)
      (fun f => by
        ext h
        exact FreeMonadAlgebra.homEquiv_naturality_right T h f)
  apply isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr
  refine ⟨fun J _ _ => ?_⟩
  exact preservesColimitsOfShape_of_natIso homIso.symm

end UniversalAlgebra

universe v8_closure_648a001eeb26884e_u0 v8_closure_648a001eeb26884e_u1 v8_closure_648a001eeb26884e_u2
theorem _root_.«UniversalAlgebra».«forget_createsFilteredColimitsOfShape» : _root_.«Specs».«UniversalAlgebra».«forget_createsFilteredColimitsOfShape».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«forget_createsFilteredColimitsOfShape_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«forget_createsLimitsOfSize» : _root_.«Specs».«UniversalAlgebra».«forget_createsLimitsOfSize».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«forget_createsLimitsOfSize_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«forget_map_isKernelPair» : _root_.«Specs».«UniversalAlgebra».«forget_map_isKernelPair».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«forget_map_isKernelPair_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«forget_preservesFilteredColimitsOfSize» : _root_.«Specs».«UniversalAlgebra».«forget_preservesFilteredColimitsOfSize».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«forget_preservesFilteredColimitsOfSize_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«hasFilteredColimitsOfSize_monadAlgebra» : _root_.«Specs».«UniversalAlgebra».«hasFilteredColimitsOfSize_monadAlgebra».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«hasFilteredColimitsOfSize_monadAlgebra_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«hasLimitsOfSize_monadAlgebra» : _root_.«Specs».«UniversalAlgebra».«hasLimitsOfSize_monadAlgebra».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«hasLimitsOfSize_monadAlgebra_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
theorem _root_.«UniversalAlgebra».«isFinitelyPresentable_freeObj» : _root_.«Specs».«UniversalAlgebra».«isFinitelyPresentable_freeObj».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} :=
  @_root_.«UniversalAlgebra».«isFinitelyPresentable_freeObj_conditional».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2} (@_root_.«UniversalAlgebra».«hasLimitsOfSize_of_isLocallyFinitelyPresentable».{v8_closure_648a001eeb26884e_u0, v8_closure_648a001eeb26884e_u1, v8_closure_648a001eeb26884e_u2})
