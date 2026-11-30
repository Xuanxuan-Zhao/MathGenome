import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RecoverLawvereTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalLawvereSemantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitaryTermMonad
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FiniteKleisliLawvereTheory

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.RecoverLawvereTheory

open FiniteKleisliLawvereTheory
open EquationalSetAlgebra (free freeAdjunction forget termMonad)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison of adjunctions over a common right adjoint
preserves the induced unit and multiplication. -/
def inducedMonadIso {C : Type u} [Category.{v} C] {D : Type w} [Category D]
    {F G : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) (b : G ⊣ R) : a.toMonad ≅ b.toMonad :=
  MonadIso.mk (Functor.isoWhiskerRight (a.leftAdjointUniq b) R)
    (a.unit_leftAdjointUniq_hom_app b) (by
      intro X
      let α := (a.leftAdjointUniq b).hom
      change R.map (a.counit.app (F.obj X)) ≫ R.map (α.app X) =
        (R.map (F.map (R.map (α.app X))) ≫ R.map (α.app (R.obj (G.obj X)))) ≫
          R.map (b.counit.app (G.obj X))
      simp only [Category.assoc, ← R.map_comp]
      rw [a.leftAdjointUniq_hom_app_counit b]
      exact congrArg R.map (a.counit.naturality (α.app X)).symm)

theorem free_model_monad_comparison : RecoverLawvereTheorySpec.MonadComparison.{u} := by
  intro L F G a b
  exact ⟨inducedMonadIso a b, rfl⟩

private def restriction {L K : LawvereTheory.{u}} (Q : L.Morphism K)
    [PreservesFiniteProducts Q.toFunctor] : K.Model.{u, u} ⥤ L.Model.{u, u} where
  obj M := ⟨Q.toFunctor ⋙ M.obj,
    inferInstanceAs (PreservesFiniteProducts (Q.toFunctor ⋙ M.obj))⟩
  map f := ObjectProperty.homMk (Functor.whiskerLeft Q.toFunctor f.hom)

private theorem theory_functor_comp {L K H : LawvereTheory.{u}} (f : L ⟶ K) (g : K ⟶ H) :
    (f ≫ g : L ⟶ H).toFunctor = f.toFunctor ⋙ g.toFunctor := rfl

private def theoryEquivalence {L K : LawvereTheory.{u}} (e : L ≅ K) : L.Obj ≌ K.Obj :=
  CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
    (eqToIso ((congrArg LawvereTheory.Morphism.toFunctor e.hom_inv_id).symm.trans
      (theory_functor_comp e.hom e.inv)))
    (eqToIso ((theory_functor_comp e.inv e.hom).symm.trans
      (congrArg LawvereTheory.Morphism.toFunctor e.inv_hom_id)))

set_option backward.isDefEq.respectTransparency false in
private def modelCompositeIso {L K : LawvereTheory.{u}} (Q : L ⟶ K) (R : K ⟶ L)
    [PreservesFiniteProducts Q.toFunctor] [PreservesFiniteProducts R.toFunctor]
    (h : Q ≫ R = 𝟙 L) : restriction R ⋙ restriction Q ≅ 𝟭 L.Model.{u, u} :=
  NatIso.ofComponents (fun M =>
    (L.modelProperty).isoMk (NatIso.ofComponents (fun X => Iso.refl (M.obj.obj X)) (by
      rintro ⟨n⟩ ⟨m⟩ f
      have hf : R.map (Q.map f) = f :=
        congrArg (fun g : L ⟶ L => g.map (n := n) (m := m) f) h
      change M.obj.map (R.map (Q.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ M.obj.map f
      rw [hf, Category.comp_id, Category.id_comp]))) (by
    intro M N f
    apply (L.modelProperty).hom_ext
    apply NatTrans.ext
    funext X
    change f.hom.app X ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app X
    rw [Category.comp_id, Category.id_comp])

private noncomputable def modelEquivalence {L K : LawvereTheory.{u}} (e : L ≅ K) :
    L.Model.{u, u} ≌ K.Model.{u, u} := by
  letI : e.hom.toFunctor.IsEquivalence := (theoryEquivalence e).isEquivalence_functor
  letI : e.inv.toFunctor.IsEquivalence := (theoryEquivalence e).isEquivalence_inverse
  exact CategoryTheory.Equivalence.mk (restriction e.inv) (restriction e.hom)
    (modelCompositeIso e.hom e.inv e.hom_inv_id).symm
    (modelCompositeIso e.inv e.hom e.inv_hom_id)

open PresentationOfLawvereTheory (signature equations presentation presentationIso)

private noncomputable def presentationEquivalence (L : LawvereTheory.{u}) :
    EquationalSetAlgebra.{u, u} (signature L) (equations L) ≌ L.Model.{u, u} :=
  (PresentedTheoryModels.equivalence (signature L) (equations L)).trans
    (modelEquivalence (presentationIso L))

private noncomputable def presentationOverSet (L : LawvereTheory.{u}) :
    (presentationEquivalence L).functor ⋙ L.underlying ≅ forget (signature L) (equations L) :=
  PresentedTheoryModels.equivalenceOverSet (signature L) (equations L)

private def transportRightIso {A B C : Type*} [Category A] [Category B] [Category C]
    (e : A ≌ B) {U : A ⥤ C} {V : B ⥤ C} (over : e.functor ⋙ V ≅ U) :
    e.inverse ⋙ U ≅ V :=
  Functor.isoWhiskerLeft _ over.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _

/-- The free model of a set of generators, obtained from the presentation of the theory. -/
noncomputable def freeModel (L : LawvereTheory.{u}) : Type u ⥤ L.Model.{u, u} :=
  free (signature L) (equations L) ⋙ (presentationEquivalence L).functor

/-- The free–forgetful adjunction for models of an arbitrary theory. -/
noncomputable def freeModelAdjunction (L : LawvereTheory.{u}) :
    freeModel L ⊣ L.underlying :=
  Adjunction.ofNatIsoRight
    ((freeAdjunction (signature L) (equations L)).comp (presentationEquivalence L).toAdjunction)
    (transportRightIso (presentationEquivalence L) (presentationOverSet L))

/-- The finitary monad of the free-model adjunction. -/
noncomputable def freeModelMonad (L : LawvereTheory.{u}) : Monad (Type u) :=
  (freeModelAdjunction L).toMonad

theorem transported_adjoint : RecoverLawvereTheorySpec.TransportedAdjunction.{u} := by
  intro L
  refine ⟨presentationEquivalence L, presentationOverSet L, freeModelAdjunction L, ?_⟩
  let S := signature L
  let E := equations L
  let e := presentationEquivalence L
  let U := forget S E
  let V : L.Model.{u, u} ⥤ Type u := L.underlying
  let over : e.functor ⋙ V ≅ U := presentationOverSet L
  funext X
  change (freeModelAdjunction L).unit.app X = (freeAdjunction S E).unit.app X ≫
    over.inv.app ((free S E).obj X)
  change (((freeAdjunction S E).comp e.toAdjunction).unit.app X) ≫
    (transportRightIso e over).hom.app ((freeModel L).obj X) = _
  rw [Adjunction.comp_unit_app]
  let A := (free S E).obj X
  have unitComparison : U.map (e.unitIso.hom.app A) ≫
      (transportRightIso e over).hom.app (e.functor.obj A) = over.inv.app A := by
    simp only [transportRightIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_inv_app,
      Functor.leftUnitor_hom_app, Category.id_comp]
    change U.map (e.unitIso.hom.app A) ≫
      over.inv.app (e.inverse.obj (e.functor.obj A)) ≫
      V.map (e.counitIso.hom.app (e.functor.obj A)) ≫ 𝟙 _ = over.inv.app A
    rw [Category.comp_id]
    refine (over.inv.naturality_assoc (e.unitIso.hom.app A) _).trans ?_
    change over.inv.app A ≫ V.map (e.functor.map (e.unitIso.hom.app A)) ≫
      V.map (e.counitIso.hom.app (e.functor.obj A)) = _
    rw [← V.map_comp]
    refine (congrArg (fun k : e.functor.obj A ⟶ e.functor.obj A => over.inv.app A ≫ V.map k)
      (e.functor_unitIso_comp A)).trans ?_
    rw [V.map_id]
    exact Category.comp_id _
  change ((freeAdjunction S E).unit.app X ≫ U.map (e.unitIso.hom.app A)) ≫
    (transportRightIso e over).hom.app (e.functor.obj A) = _
  exact (Category.assoc _ _ _).trans
    (congrArg ((freeAdjunction S E).unit.app X ≫ ·) unitComparison)

theorem free_model_monad_finitary : RecoverLawvereTheorySpec.Finitary.{u} := by
  intro L F a
  let S := signature L
  let E := equations L
  let i : (termMonad S E).toFunctor ≅ (freeModelMonad L).toFunctor :=
    Functor.isoWhiskerLeft (free S E) (presentationOverSet L).symm ≪≫
      (Functor.associator _ _ _).symm
  let j : (termMonad S E).toFunctor ≅ a.toMonad.toFunctor :=
    i ≪≫ MonadIso.toNatIso (inducedMonadIso (freeModelAdjunction L) a)
  constructor
  intro J _ _
  have : PreservesColimitsOfShape J (termMonad S E).toFunctor := inferInstance
  exact preservesColimitsOfShape_of_natIso j

instance freeModelMonad_preservesFilteredColimits (L : LawvereTheory.{u}) :
    PreservesFilteredColimitsOfSize.{u, u} (freeModelMonad L).toFunctor :=
  free_model_monad_finitary L (freeModel L) (freeModelAdjunction L)

/-- The covariant representable model on an arity. -/
noncomputable def representable (L : LawvereTheory.{u}) (n : Nat) : L.Model.{u, u} :=
  ⟨coyoneda.obj (Opposite.op (L.obj n)),
    inferInstanceAs (PreservesFiniteProducts (coyoneda.obj (Opposite.op (L.obj n))))⟩

/-- The Yoneda bijection in projection coordinates. -/
noncomputable def representableHomEquiv (L : LawvereTheory.{u}) (n : Nat) (M : L.Model.{u, u}) :
    (representable L n ⟶ M) ≃ (Fin n → M.Carrier) :=
  ((L.modelProperty.fullyFaithfulι.homEquiv.trans coyonedaEquiv).trans (M.coordinateEquiv n))

theorem representableHomEquiv_apply (L : LawvereTheory.{u}) (n : Nat) (M : L.Model.{u, u})
    (f : representable L n ⟶ M) (i : Fin n) :
    representableHomEquiv L n M f i = (L.underlying.map f) (L.π i) :=
  map_coyonedaEquiv f.hom (L.π i)

theorem representable_free : RecoverLawvereTheorySpec.RepresentableFree.{u} := by
  intro L n
  exact ⟨(representable L n).property, fun M =>
    ⟨representableHomEquiv L n M, representableHomEquiv_apply L n M⟩⟩


section Recovery

variable {L : LawvereTheory.{u}} {F : Type u ⥤ L.Model.{u, u}} (a : F ⊣ L.underlying)

/-- The canonical isomorphism between the finite free model and the representable. -/
noncomputable def freeRepresentableIso (n : Nat) : F.obj (Arity n) ≅ representable L n := by
  let E := a.homEquiv (Arity n) (representable L n)
  let E' := representableHomEquiv L n (F.obj (Arity n))
  let forward := E.symm (componentsEquiv (fun i => L.π i))
  let backward := E'.symm (fun i => a.unit.app (Arity n) (ULift.up i))
  have hf (i : Fin n) :
      L.underlying.map forward (a.unit.app (Arity n) (ULift.up i)) = L.π i := by
    have h := E.apply_symm_apply (componentsEquiv (fun i => L.π i))
    change a.homEquiv _ _ forward = _ at h
    rw [Adjunction.homEquiv_unit] at h
    exact congrArg (fun f : Arity.{u} n ⟶ L.Hom n 1 => f (ULift.up i)) h
  have hb (i : Fin n) :
      L.underlying.map backward (L.π i) = a.unit.app (Arity n) (ULift.up i) := by
    rw [← representableHomEquiv_apply]
    exact congrFun (E'.apply_symm_apply _) i
  refine ⟨forward, backward, ?_, ?_⟩
  · apply (a.homEquiv _ _).injective
    apply ConcreteCategory.hom_ext
    rintro ⟨i⟩
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    change L.underlying.map backward (L.underlying.map forward
      (a.unit.app (Arity n) (ULift.up i))) = a.unit.app (Arity n) (ULift.up i)
    rw [hf, hb]
  · apply (representableHomEquiv L n _).injective
    funext i
    simp only [representableHomEquiv_apply, Functor.map_comp]
    change L.underlying.map forward (L.underlying.map backward (L.π i)) = L.π i
    rw [hb, hf]

/-- The finite operations of the free-model monad are the operations of the theory. -/
noncomputable def operationEquiv (n : Nat) : a.toMonad.obj (Arity n) ≃ L.Hom n 1 :=
  (L.underlying.mapIso (freeRepresentableIso a n)).toEquiv

@[simp] theorem operationEquiv_unit (n : Nat) (i : Fin n) :
    operationEquiv a n (a.unit.app (Arity n) (ULift.up i)) = L.π i := by
  have h := (a.homEquiv (Arity n) (representable L n)).apply_symm_apply
    (componentsEquiv (fun i => L.π i))
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun f : Arity.{u} n ⟶ L.Hom n 1 => f (ULift.up i)) h

private noncomputable def representableMap {n m : Nat} (f : L.Hom n m) :
    representable L m ⟶ representable L n :=
  ObjectProperty.homMk (coyoneda.map
    (Quiver.Hom.op (show L.obj n ⟶ L.obj m from f)))

private theorem representableMap_comp {n m k : Nat} (f : L.Hom n m) (g : L.Hom m k) :
    representableMap (L.comp f g) = representableMap g ≫ representableMap f := by
  apply (L.modelProperty).hom_ext
  exact coyoneda.map_comp (Quiver.Hom.op (show L.obj m ⟶ L.obj k from g))
    (Quiver.Hom.op (show L.obj n ⟶ L.obj m from f))

private noncomputable def freeMap {n m : Nat} (f : L.Hom n m) :
    F.obj (Arity m) ⟶ F.obj (Arity n) :=
  (freeRepresentableIso a m).hom ≫ representableMap f ≫ (freeRepresentableIso a n).inv

private theorem freeMap_comp {n m k : Nat} (f : L.Hom n m) (g : L.Hom m k) :
    freeMap a (L.comp f g) = freeMap a g ≫ freeMap a f := by
  simp only [freeMap, representableMap_comp, Category.assoc, Iso.inv_hom_id_assoc]

private noncomputable def tupleEquiv (n m : Nat) :
    L.Hom n m ≃ (LawvereTheory.ofMonad a.toMonad).Hom n m :=
  (L.tupleEquiv n m).trans (Equiv.piCongrRight (fun _ => (operationEquiv a n).symm))

private theorem tupleEquiv_apply {n m : Nat} (f : L.Hom n m) (i : Fin m) :
    tupleEquiv a n m f i = (operationEquiv a n).symm (L.comp f (L.π i)) := rfl

private theorem freeMap_on_generators {n m : Nat} (f : L.Hom n m) (i : Fin m) :
    L.underlying.map (freeMap a f) (a.unit.app (Arity m) (ULift.up i)) =
      tupleEquiv a n m f i := by
  simp only [freeMap, Functor.map_comp, types_comp_apply]
  change (operationEquiv a n).symm
    (L.comp f (operationEquiv a m (a.unit.app (Arity m) (ULift.up i)))) = _
  rw [operationEquiv_unit, tupleEquiv_apply]

private theorem freeMap_underlying {n m : Nat} (f : L.Hom n m) :
    a.toMonad.map (componentsEquiv (tupleEquiv a n m f)) ≫ a.toMonad.μ.app (Arity n) =
      L.underlying.map (freeMap a f) := by
  have h : a.homEquiv (Arity m) (F.obj (Arity n)) (freeMap a f) =
      componentsEquiv (tupleEquiv a n m f) := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i⟩
    rw [Adjunction.homEquiv_unit]
    exact freeMap_on_generators a f i
  rw [← h]
  change L.underlying.map (F.map (a.homEquiv _ _ (freeMap a f))) ≫
      L.underlying.map (a.counit.app (F.obj (Arity n))) = _
  rw [← Functor.map_comp]
  exact congrArg L.underlying.map
    ((a.homEquiv (Arity m) (F.obj (Arity n))).symm_apply_apply (freeMap a f))

private theorem tupleEquiv_comp {n m k : Nat} (f : L.Hom n m) (g : L.Hom m k) :
    tupleEquiv a n k (L.comp f g) =
      (LawvereTheory.ofMonad a.toMonad).comp (tupleEquiv a n m f) (tupleEquiv a m k g) := by
  funext i
  rw [FiniteKleisliLawvereTheory.comp_apply, ← types_comp_apply, freeMap_underlying]
  rw [← freeMap_on_generators, freeMap_comp, Functor.map_comp, types_comp_apply,
    freeMap_on_generators]
  rfl

private theorem tupleEquiv_pure {n m : Nat} (f : Fin m → Fin n) :
    tupleEquiv a n m (L.pure f) = (LawvereTheory.ofMonad a.toMonad).pure f := by
  funext i
  rw [tupleEquiv_apply, pure_apply]
  apply (operationEquiv a n).injective
  rw [Equiv.apply_symm_apply]
  change L.comp (L.pure f) (L.π i) = operationEquiv a n (a.unit.app _ (ULift.up (f i)))
  rw [operationEquiv_unit]
  exact (L.pure_comp f (fun _ : Fin 1 => i)).symm

/-- Recovery as an isomorphism of arity-indexed theories commuting with the pure functors. -/
noncomputable def theoryIso : L ≅ LawvereTheory.ofMonad a.toMonad where
  hom := {
    map := fun {n m} => tupleEquiv a n m
    map_id := fun n => by
      rw [← L.pure_id n, tupleEquiv_pure, (LawvereTheory.ofMonad a.toMonad).pure_id]
    map_comp := tupleEquiv_comp a
    map_pure := tupleEquiv_pure a }
  inv := {
    map := fun {n m} => (tupleEquiv a n m).symm
    map_id := fun n => by
      apply (tupleEquiv a n n).injective
      rw [Equiv.apply_symm_apply, ← L.pure_id n, tupleEquiv_pure,
        (LawvereTheory.ofMonad a.toMonad).pure_id]
    map_comp := fun {n m k} f g => by
      apply (tupleEquiv a n k).injective
      rw [Equiv.apply_symm_apply, tupleEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    map_pure := fun {n m} f => by
      apply (tupleEquiv a n m).injective
      rw [Equiv.apply_symm_apply, tupleEquiv_pure] }
  hom_inv_id := by
    apply LawvereTheory.Morphism.ext
    funext n m f
    exact (tupleEquiv a n m).symm_apply_apply f
  inv_hom_id := by
    apply LawvereTheory.Morphism.ext
    funext n m f
    exact (tupleEquiv a n m).apply_symm_apply f

theorem theoryIso_apply {n m : Nat} (f : L.Hom n m) (i : Fin m) :
    operationEquiv a n ((theoryIso a).hom.map f i) = L.comp f (L.π i) :=
  (operationEquiv a n).apply_symm_apply _

theorem recover_theory : RecoverLawvereTheorySpec.TheoryRecovery.{u} := by
  intro L F a
  exact ⟨theoryIso a, operationEquiv a, operationEquiv_unit a, theoryIso_apply a⟩

end Recovery

end UniversalAlgebra.RecoverLawvereTheory
