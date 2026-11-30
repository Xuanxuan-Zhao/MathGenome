import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheoryMonadCorrespondence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RecoverLawvereTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FiniteTheoryMonadMorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitaryMonadModelEquivalence

import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RecoverLawvereTheory
/-! Assembly of the Lawvere theory–finitary monad correspondence. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.LawvereTheoryMonadCorrespondence

open RecoverLawvereTheorySpec (MonadComparison Finitary TheoryRecovery RepresentableFree
  TransportedAdjunction)
open LawvereTheoryMonadCorrespondenceSpec
open Specs.UniversalAlgebra.LawvereTheory (model underlying)
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)
open FiniteTheoryMonadMorphisms (theoryFunctor toTheoryHom)
open FiniteKleisliLawvereTheory (Arity componentsEquiv)

private theorem freeAdjunctionExists (transport : TransportedAdjunction.{u})
    (L : LawvereTheory.{u}) :
    ∃ F : Type u ⥤ model.{u, u} L, Nonempty (F ⊣ underlying L) := by
  let S := PresentationOfLawvereTheorySpec.signatureValue L
  let E := PresentationOfLawvereTheorySpec.equationsValue L
  let := EquationalSetAlgebraSpec.categoryValue.{u, u} S E
  obtain ⟨e, _, a, _⟩ := transport L
  exact ⟨FreeEquationalSetAlgebraSpec.freeFunctorValue S E ⋙ e.functor, ⟨a⟩⟩

theorem theory_equivalence_conditional (_comparison : MonadComparison.{u})
    (finitary : Finitary.{u}) (recover : TheoryRecovery.{u})
    (_representable : RepresentableFree.{u}) (transport : TransportedAdjunction.{u}) :
    TheoryEquivalence.{u} := by
  let : theoryFunctor.{u}.IsEquivalence := {
    full := FiniteTheoryMonadMorphisms.theoryFunctor_full
    faithful := FiniteTheoryMonadMorphisms.theoryFunctor_faithful
    essSurj := ⟨fun L => by
      obtain ⟨F, ⟨a⟩⟩ := freeAdjunctionExists transport L
      obtain ⟨e, _, _⟩ := recover L F a
      exact ⟨⟨a.toMonad, finitary L F a⟩, ⟨e.symm⟩⟩⟩ }
  let e := theoryFunctor.{u}.asEquivalence
  refine ⟨e, rfl, fun L => ⟨freeAdjunctionExists transport L, ?_⟩⟩
  intro F a
  obtain ⟨i, _, _⟩ := recover L F a
  refine ⟨finitary L F a, ⟨theoryFunctor.preimageIso ?_⟩⟩
  exact e.counitIso.app L ≪≫ i

open FinitaryMonadModelEquivalence (toModel toAlgebra equivalence reconstruct_model_action)

private noncomputable def modelAdjunction (T : Monad (Type u))
    [PreservesFilteredColimits T.toFunctor] :
    T.free ⋙ toModel T ⊣ underlying (ofMonad T) :=
  T.adj.comp (equivalence T).toAdjunction

private theorem unitCarrier (T : Monad (Type u))
    [PreservesFilteredColimits T.toFunctor] (A : T.Algebra) :
    T.forget.map ((equivalence T).unitIso.hom.app A) = 𝟙 A.A :=
  rfl

private theorem counitCarrier (T : Monad (Type u))
    [PreservesFilteredColimits T.toFunctor] (A : T.Algebra) :
    (underlying (ofMonad T)).map ((equivalence T).counitIso.hom.app (toModel T |>.obj A)) =
      𝟙 A.A := by
  let e := equivalence T
  have h := (underlying (ofMonad T)).congr_map (e.functor_unitIso_comp A)
  change T.forget.map (e.unitIso.hom.app A) ≫
    (underlying (ofMonad T)).map (e.counitIso.hom.app (e.functor.obj A)) = 𝟙 A.A at h
  rw [unitCarrier] at h
  exact (Category.id_comp (obj := Type u) _).symm.trans h

private noncomputable def modelMonadIso (T : Monad (Type u))
    [PreservesFilteredColimits T.toFunctor] : (modelAdjunction T).toMonad ≅ T := by
  refine MonadIso.mk (Iso.refl T.toFunctor) ?_ ?_
  · intro X
    change (modelAdjunction T).unit.app X ≫ 𝟙 (T.obj X) = T.η.app X
    refine (Category.comp_id (obj := Type u) _).trans ?_
    change (T.adj.comp (equivalence T).toAdjunction).unit.app X = _
    erw [Adjunction.comp_unit_app]
  · intro X
    change (modelAdjunction T).toMonad.μ.app X ≫ 𝟙 (T.obj X) =
      𝟙 (T.obj (T.obj X)) ≫ T.map (𝟙 (T.obj X)) ≫ T.μ.app X
    erw [Category.comp_id, Category.id_comp, T.toFunctor.map_id, Category.id_comp]
    change (underlying (ofMonad T)).map
      ((T.adj.comp (equivalence T).toAdjunction).counit.app ((toModel T).obj (T.free.obj X))) = _
    erw [Adjunction.comp_counit_app, Functor.map_comp]
    change (T.adj.counit.app (toAlgebra T |>.obj ((toModel T).obj (T.free.obj X)))).f ≫
      (underlying (ofMonad T)).map
        ((equivalence T).counitIso.hom.app ((toModel T).obj (T.free.obj X))) = _
    erw [counitCarrier, Category.comp_id]
    change T.map (𝟙 (T.obj X)) ≫ (toAlgebra T |>.obj ((toModel T).obj (T.free.obj X))).a = _
    erw [T.toFunctor.map_id, Category.id_comp]
    exact reconstruct_model_action (T.free.obj X)

theorem free_model_monad_conditional (comparison : MonadComparison.{u})
    (_finitary : Finitary.{u}) (_recover : TheoryRecovery.{u})
    (_representable : RepresentableFree.{u}) (_transport : TransportedAdjunction.{u}) :
    FreeModelMonad.{u} := by
  intro T F a
  let : PreservesFilteredColimits T.obj.toFunctor := T.property
  obtain ⟨i, _⟩ := comparison (ofMonad T.obj) F _ a (modelAdjunction T.obj)
  exact ⟨i ≪≫ modelMonadIso T.obj⟩

open Specs.UniversalAlgebra.LawvereTheory (toFunctor)
open FinitaryMonadModelEquivalence (evaluate)

private theorem preservesProducts {L K : LawvereTheory.{u}} (Q : L.Morphism K) :
    PreservesFiniteProducts (toFunctor Q) := by
  refine ⟨fun r => ⟨?_⟩⟩
  intro D
  let F := toFunctor Q
  let a := D.obj ∘ Discrete.mk
  let b := F.obj ∘ a
  let p := Fintype.card (Σ i : Fin r, Fin (a i).arity)
  let e : (Σ i : Fin r, Fin (a i).arity) ≃ Fin p := Fintype.equivFin _
  let g (i : Fin r) : L.obj p ⟶ a i := L.pure (fun j => e ⟨i, j⟩)
  let h (i : Fin r) : K.obj p ⟶ b i := K.pure (fun j => e ⟨i, j⟩)
  have mapped : IsLimit (F.mapCone (Fan.mk (L.obj p) g)) := by
    refine (isLimitMapConeFanMkEquiv F a g).symm ?_
    refine (K.sumFanIsLimit b e).ofIsoLimit (Fan.ext (Iso.refl _) fun i => ?_)
    change h i = 𝟙 _ ≫ F.map (g i)
    rw [Category.id_comp]
    exact (Q.map_pure _).symm
  have : PreservesLimit (Discrete.functor a) F :=
    preservesLimit_of_preserves_limit_cone (L.sumFanIsLimit a e) mapped
  exact preservesLimit_of_iso_diagram F (Discrete.natIsoFunctor (F := D)).symm

/-- Precomposition restricts to product-preserving models because theory maps
preserve the chosen finite products. -/
private def restrictModels {L K : LawvereTheory.{u}} (Q : L.Morphism K) :
    model.{u, u} K ⥤ model.{u, u} L :=
  (L.modelProperty.{u, u}).lift ((K.modelProperty.{u, u}).ι ⋙ precompose Q) fun M => by
    let : PreservesFiniteProducts (toFunctor Q) := preservesProducts Q
    let : PreservesFiniteProducts M.obj := M.property
    change PreservesFiniteProducts (toFunctor Q ⋙ M.obj)
    infer_instance

private theorem evaluate_restriction {T U : Monad (Type u)} (p : T ⟶ U) (A : U.Algebra)
    {n : Nat} (s : T.obj (Arity n)) (x : Fin n → A.A) :
    evaluate ((Monad.algebraFunctorOfMonadHom p).obj A) s x =
      evaluate A (p.app (Arity n) s) x := by
  let j : Arity n ⟶ A.A := componentsEquiv x
  change A.a (p.app A.A (T.map j s)) = A.a (U.map j (p.app (Arity n) s))
  exact congrArg (fun y => A.a y) (types_congr_hom (p.toNatTrans.naturality j) s)

open LawvereTheory.Model (chosenPowerEquiv ChosenPower)

private noncomputable def restrictedModelIso {T U : Monad (Type u)}
    (p : T ⟶ U) (A : U.Algebra) :
    (toModel T).obj ((Monad.algebraFunctorOfMonadHom p).obj A) ≅
      (restrictModels (toTheoryHom p)).obj ((toModel U).obj A) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X => Iso.refl (ChosenPower A.A X.arity)) (by
    intro X Y f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    erw [Category.comp_id, Category.id_comp]
    apply ConcreteCategory.hom_ext
    intro x
    let input := (chosenPowerEquiv A.A X.arity).symm x
    change chosenPowerEquiv A.A Y.arity
        (fun i => evaluate ((Monad.algebraFunctorOfMonadHom p).obj A) (f i) input) =
      chosenPowerEquiv A.A Y.arity (fun i => evaluate A (p.app (Arity X.arity) (f i)) input)
    simp only [evaluate_restriction]))

private noncomputable def restrictionIso {T U : Monad (Type u)} (p : T ⟶ U) :
    Monad.algebraFunctorOfMonadHom p ⋙ toModel T ≅
      toModel U ⋙ restrictModels (toTheoryHom p) :=
  NatIso.ofComponents (restrictedModelIso p) (by
    intro A B f
    apply LawvereTheory.Model.hom_ext
    change f.f ≫ 𝟙 B.A = 𝟙 A.A ≫ f.f
    rw [Category.comp_id, Category.id_comp])

theorem model_compatibility_conditional (_comparison : MonadComparison.{u})
    (_finitary : Finitary.{u}) (_recover : TheoryRecovery.{u})
    (_representable : RepresentableFree.{u}) (_transport : TransportedAdjunction.{u}) :
    ModelCompatibility.{u} := by
  let (T : FinitarySetMonad.{u}) : PreservesFilteredColimits T.obj.toFunctor := T.property
  refine ⟨fun T => equivalence T.obj, fun T => FinitaryMonadModelEquivalence.comparison T.obj, ?_⟩
  intro T U p
  exact ⟨restrictModels (toTheoryHom p), rfl, rfl, restrictionIso p, fun _ => HEq.rfl⟩

end UniversalAlgebra.LawvereTheoryMonadCorrespondence

universe v8_closure_386cf85a6903bbf8_u0
theorem _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«free_model_monad» : _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondenceSpec».«FreeModelMonad».{v8_closure_386cf85a6903bbf8_u0} :=
  @_root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«free_model_monad_conditional».{v8_closure_386cf85a6903bbf8_u0} (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_comparison».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_finitary».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«recover_theory».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«representable_free».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«transported_adjoint».{v8_closure_386cf85a6903bbf8_u0})
theorem _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«model_compatibility» : _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondenceSpec».«ModelCompatibility».{v8_closure_386cf85a6903bbf8_u0} :=
  @_root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«model_compatibility_conditional».{v8_closure_386cf85a6903bbf8_u0} (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_comparison».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_finitary».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«recover_theory».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«representable_free».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«transported_adjoint».{v8_closure_386cf85a6903bbf8_u0})
theorem _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«theory_equivalence» : _root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondenceSpec».«TheoryEquivalence».{v8_closure_386cf85a6903bbf8_u0} :=
  @_root_.«UniversalAlgebra».«LawvereTheoryMonadCorrespondence».«theory_equivalence_conditional».{v8_closure_386cf85a6903bbf8_u0} (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_comparison».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«free_model_monad_finitary».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«recover_theory».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«representable_free».{v8_closure_386cf85a6903bbf8_u0}) (@_root_.«UniversalAlgebra».«RecoverLawvereTheory».«transported_adjoint».{v8_closure_386cf85a6903bbf8_u0})
