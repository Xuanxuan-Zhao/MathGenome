import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FiniteKleisliLawvereTheory
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitaryFunctorSupports

/-! The finite Kleisli construction is fully faithful on finitary set monads. -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.FiniteTheoryMonadMorphisms

open UniversalAlgebra.FiniteKleisliLawvereTheory
open Specs.UniversalAlgebra.FinitaryFunctorSupports
open UniversalAlgebra.FinitaryFunctorSupports
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms
  (ToTheoryHomBijective ExistsUniqueLift TheoryFunctorFullyFaithful)

abbrev toTheoryHom {T U : Monad (Type u)} (p : T ⟶ U) :
    (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U) :=
  Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms.toTheoryHom p

abbrev theoryFunctor : FinitarySetMonad.{u} ⥤ LawvereTheory.{u} :=
  Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms.theoryFunctor

private theorem map_comp_apply (F : Type u ⥤ Type u) {X Y Z : Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) :=
  types_congr_hom (F.map_comp f g) x

variable {T U : Monad (Type u)}

private def arityComponent
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (n : Nat) :
    T.obj (Arity n) ⟶ U.obj (Arity n) :=
  ↾fun s => Q.map (n := n) (m := 1) (fun _ => s) 0

private theorem map_tuple
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {n m : Nat} (f : (LawvereTheory.ofMonad T).Hom n m) (i : Fin m) :
    Q.map f i = arityComponent Q n (f i) := by
  have h := congrFun (Q.map_comp f ((LawvereTheory.ofMonad T).pure (fun _ : Fin 1 => i))) 0
  rw [comp_pure T, Q.map_pure, comp_pure U] at h
  exact h.symm

private theorem pure_comp_operation (T : Monad (Type u)) {m n : Nat} (f : Arity m ⟶ Arity n)
    (s : T.obj (Arity m)) :
    (LawvereTheory.ofMonad T).comp
      ((LawvereTheory.ofMonad T).pure (fun i => (f (ULift.up i)).down))
      (fun _ : Fin 1 => s) = fun _ => T.map f s := by
  have h : componentsEquiv ((LawvereTheory.ofMonad T).pure (fun i => (f (ULift.up i)).down)) =
      f ≫ T.η.app (Arity n) := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i⟩
    rfl
  funext i
  change T.μ.app (Arity n) (T.map (componentsEquiv
    ((LawvereTheory.ofMonad T).pure (fun i => (f (ULift.up i)).down))) s) = _
  rw [h, map_comp_apply]
  exact types_congr_hom (T.right_unit (Arity n)) (T.map f s)

@[reassoc] private theorem arityComponent_natural
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {m n : Nat} (f : Arity m ⟶ Arity n) :
    T.map f ≫ arityComponent Q n = arityComponent Q m ≫ U.map f := by
  apply ConcreteCategory.hom_ext
  intro s
  have h := congrFun (Q.map_comp
    ((LawvereTheory.ofMonad T).pure (fun i => (f (ULift.up i)).down)) (fun _ : Fin 1 => s)) 0
  rw [pure_comp_operation T, Q.map_pure] at h
  have hq : Q.map (n := m) (m := 1) (fun _ => s) = fun _ => arityComponent Q m s := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [hq, pure_comp_operation U] at h
  exact h

private noncomputable def finiteSubsetArity {X : Type u} (S : Finset X) :
    (↥S : Type u) ≅ Arity.{u} S.card :=
  (S.equivFin.trans Equiv.ulift.symm).toIso

private noncomputable def stageMap
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {X : Type u} (S : Finset X) : T.obj (↥S : Type u) ⟶ U.obj (↥S : Type u) :=
  T.map (finiteSubsetArity S).hom ≫ arityComponent Q S.card ≫ U.map (finiteSubsetArity S).inv

private theorem stageMap_natural
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {X : Type u} {S R : Finset X} (f : (↥S : Type u) ⟶ ↥R) :
    T.map f ≫ stageMap Q R = stageMap Q S ≫ U.map f := by
  let eS := finiteSubsetArity S
  let eR := finiteSubsetArity R
  let g := eS.inv ≫ f ≫ eR.hom
  have hf : f ≫ eR.hom = eS.hom ≫ g := by simp [g]
  have hg : g ≫ eR.inv = eS.inv ≫ f := by simp [g]
  change T.map f ≫ T.map eR.hom ≫ arityComponent Q R.card ≫ U.map eR.inv =
    (T.map eS.hom ≫ arityComponent Q S.card ≫ U.map eS.inv) ≫ U.map f
  rw [← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, Category.assoc,
    arityComponent_natural_assoc]
  simp only [Category.assoc, ← Functor.map_comp, hg]

private noncomputable def liftCocone
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (X : Type u) :
    Cocone (finiteSubsetDiagram X ⋙ (T : Type u ⥤ Type u)) where
  pt := U.obj X
  ι :=
    { app := fun S => stageMap Q S ≫ U.map (inclusion S)
      naturality := by
        intro S R f
        change T.map (subsetInclusion (leOfHom f)) ≫ (stageMap Q R ≫ U.map (inclusion R)) =
          (stageMap Q S ≫ U.map (inclusion S)) ≫ 𝟙 _
        rw [← Category.assoc, stageMap_natural, Category.assoc, ← Functor.map_comp, Category.comp_id]
        rfl }

private theorem map_tuple_components
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {n m : Nat} (t : (LawvereTheory.ofMonad T).Hom n m) :
    componentsEquiv (Q.map t) = componentsEquiv t ≫ arityComponent Q n := by
  apply ConcreteCategory.hom_ext
  intro i
  exact map_tuple Q t i.down

private theorem arityComponent_substitution
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {n m : Nat} (t : (LawvereTheory.ofMonad T).Hom n m) (s : T.obj (Arity m)) :
    arityComponent Q n (T.μ.app (Arity n) (T.map (componentsEquiv t) s)) =
      U.μ.app (Arity n) (U.map (componentsEquiv (Q.map t)) (arityComponent Q m s)) := by
  let g : (LawvereTheory.ofMonad T).Hom m 1 := fun _ => s
  calc
    _ = Q.map ((LawvereTheory.ofMonad T).comp t g) 0 :=
      (map_tuple Q ((LawvereTheory.ofMonad T).comp t g) 0).symm
    _ = (LawvereTheory.ofMonad U).comp (Q.map t) (Q.map g) 0 :=
      congrFun (Q.map_comp t g) 0
    _ = _ := rfl

variable [PreservesFilteredColimits (T : Type u ⥤ Type u)]

private noncomputable def supportColimit (T : Monad (Type u))
    [PreservesFilteredColimits (T : Type u ⥤ Type u)] (X : Type u) :
    IsColimit ((T : Type u ⥤ Type u).mapCocone (finiteSubsetCocone X)) := by
  classical
  exact isColimitOfPreserves (T : Type u ⥤ Type u)
    (Classical.choice (finite_subset_is_colimit X))

private noncomputable def liftApp
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (X : Type u) :
    T.obj X ⟶ U.obj X :=
  (supportColimit T X).desc (liftCocone Q X)

private theorem liftApp_inclusion
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {X : Type u} (S : Finset X) :
    T.map (inclusion S) ≫ liftApp Q X = stageMap Q S ≫ U.map (inclusion S) :=
  (supportColimit T X).fac (liftCocone Q X) S

private theorem liftApp_arity
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {X : Type u} {n : Nat} (j : Arity n ⟶ X) :
    T.map j ≫ liftApp Q X = arityComponent Q n ≫ U.map j := by
  classical
  let S := Finset.univ.image fun i : Fin n => j (ULift.up i)
  let f : Arity n ⟶ (↥S : Type u) :=
    ↾fun i => ⟨j i, Finset.mem_image.mpr ⟨i.down, Finset.mem_univ _, rfl⟩⟩
  have hj : f ≫ inclusion S = j := by
    apply ConcreteCategory.hom_ext
    intro i
    rfl
  let e := finiteSubsetArity S
  calc
    T.map j ≫ liftApp Q X = T.map f ≫ (T.map (inclusion S) ≫ liftApp Q X) := by
      rw [← Functor.map_comp_assoc, hj]
    _ = T.map (f ≫ e.hom) ≫ arityComponent Q S.card ≫ U.map e.inv ≫ U.map (inclusion S) := by
      rw [liftApp_inclusion]
      simp only [stageMap, e, Category.assoc, Functor.map_comp]
    _ = arityComponent Q n ≫ U.map j := by
      rw [arityComponent_natural_assoc]
      simp only [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc, hj]

private theorem liftApp_arity_apply
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U))
    {X : Type u} {n : Nat} (j : Arity n ⟶ X) (s : T.obj (Arity n)) :
    liftApp Q X (T.map j s) = U.map j (arityComponent Q n s) :=
  types_congr_hom (liftApp_arity Q j) s

private theorem exists_tuple_support {X : Type u} {I : Type} [Finite I] (x : I → T.obj X) :
    ∃ (n : Nat) (j : Arity n ⟶ X) (s : I → T.obj (Arity n)),
      ∀ i, T.map j (s i) = x i := by
  obtain ⟨S, s, hs⟩ := tuple_lift (T : Type u ⥤ Type u) x
  choose t ht using fun i => enumerated_representative (T : Type u ⥤ Type u) S (s i)
  exact ⟨S.card, enumeratedInclusion S, t, fun i => (ht i).trans (hs i)⟩

private theorem exists_arity_support {X : Type u} (x : T.obj X) :
    ∃ (n : Nat) (j : Arity n ⟶ X) (s : T.obj (Arity n)), T.map j s = x := by
  obtain ⟨n, j, s, hs⟩ := exists_tuple_support (T := T) (fun _ : Unit => x)
  exact ⟨n, j, s (), hs ()⟩

private noncomputable def liftNat
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) :
    (T : Type u ⥤ Type u) ⟶ (U : Type u ⥤ Type u) where
  app := liftApp Q
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n, j, s, rfl⟩ := exists_arity_support (T := T) x
    change liftApp Q Y (T.map f (T.map j s)) = U.map f (liftApp Q X (T.map j s))
    rw [← map_comp_apply (T : Type u ⥤ Type u) j f, liftApp_arity_apply,
      map_comp_apply, liftApp_arity_apply]

private theorem lift_unit
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (X : Type u) :
    T.η.app X ≫ liftApp Q X = U.η.app X := by
  apply ConcreteCategory.hom_ext
  intro x
  let j : Arity.{u} 1 ⟶ X := ↾fun _ => x
  have ht : T.η.app X x = T.map j (T.η.app (Arity 1) (ULift.up 0)) :=
    types_congr_hom (T.η.naturality j) (ULift.up (0 : Fin 1))
  have hu : U.η.app X x = U.map j (U.η.app (Arity 1) (ULift.up 0)) :=
    types_congr_hom (U.η.naturality j) (ULift.up (0 : Fin 1))
  have hq : arityComponent Q 1 (T.η.app (Arity 1) (ULift.up 0)) =
      U.η.app (Arity 1) (ULift.up 0) :=
    congrFun (Q.map_pure (fun _ : Fin 1 => (0 : Fin 1))) 0
  change liftApp Q X (T.η.app X x) = U.η.app X x
  rw [ht, liftApp_arity_apply, hq, ← hu]

private theorem lift_mul
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (X : Type u) :
    T.μ.app X ≫ liftApp Q X = (T.map (liftApp Q X) ≫ liftApp Q (U.obj X)) ≫ U.μ.app X := by
  apply ConcreteCategory.hom_ext
  intro w
  obtain ⟨m, b, s, rfl⟩ := exists_arity_support (T := T) w
  obtain ⟨n, j, t, ht⟩ := exists_tuple_support (T := T) (fun i : Fin m => b (ULift.up i))
  change (LawvereTheory.ofMonad T).Hom n m at t
  have hb : b = componentsEquiv t ≫ T.map j := by
    apply ConcreteCategory.hom_ext
    intro i
    exact (ht i.down).symm
  have hq : b ≫ liftApp Q X = componentsEquiv (Q.map t) ≫ U.map j := by
    rw [hb, Category.assoc, liftApp_arity, ← Category.assoc, map_tuple_components]
  change liftApp Q X (T.μ.app X (T.map b s)) =
    U.μ.app X (liftApp Q (U.obj X) (T.map (liftApp Q X) (T.map b s)))
  calc
    _ = liftApp Q X (T.map j (T.μ.app (Arity n) (T.map (componentsEquiv t) s))) := by
      rw [hb, map_comp_apply]
      exact congrArg (fun x => liftApp Q X x)
        (T.μ.naturality_apply j (T.map (componentsEquiv t) s))
    _ = U.map j (U.μ.app (Arity n) (U.map (componentsEquiv (Q.map t))
        (arityComponent Q m s))) := by
      rw [liftApp_arity_apply, arityComponent_substitution]
    _ = U.μ.app X (U.map (b ≫ liftApp Q X) (arityComponent Q m s)) := by
      rw [hq, map_comp_apply]
      exact (U.μ.naturality_apply j _).symm
    _ = _ := by
      rw [← map_comp_apply, liftApp_arity_apply]

private noncomputable def liftHom
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) : T ⟶ U where
  toNatTrans := liftNat Q
  app_η := lift_unit Q
  app_μ := lift_mul Q

private theorem liftHom_app_finite
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) (n : Nat)
    (s : T.obj (Arity n)) : (liftHom Q).app (Arity n) s = arityComponent Q n s := by
  have h := liftApp_arity Q (𝟙 (Arity n))
  rw [(T : Type u ⥤ Type u).map_id, (U : Type u ⥤ Type u).map_id,
    Category.id_comp, Category.comp_id] at h
  exact types_congr_hom h s

private theorem toTheoryHom_liftHom
    (Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U)) :
    toTheoryHom (liftHom Q) = Q := by
  apply LawvereTheory.Morphism.ext
  funext n m f i
  exact (liftHom_app_finite Q n (f i)).trans (map_tuple Q f i).symm

private theorem toTheoryHom_injective :
    Function.Injective (toTheoryHom (T := T) (U := U)) := by
  intro p q h
  apply MonadHom.ext' p q
  funext X
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨n, j, s, rfl⟩ := exists_arity_support (T := T) x
  have hn : p.app (Arity n) s = q.app (Arity n) s :=
    congrArg (fun Q : (LawvereTheory.ofMonad T).Morphism (LawvereTheory.ofMonad U) =>
      Q.map (n := n) (m := 1) (fun _ => s) 0) h
  change p.app X (T.map j s) = q.app X (T.map j s)
  rw [p.toNatTrans.naturality_apply, q.toNatTrans.naturality_apply, hn]

theorem toTheoryHom_bijective : ToTheoryHomBijective.{u} := by
  intro T U _ _
  exact ⟨toTheoryHom_injective, fun Q => ⟨liftHom Q, toTheoryHom_liftHom Q⟩⟩

theorem existsUnique_lift : ExistsUniqueLift.{u} := by
  intro T U _ _ Q
  refine ⟨liftHom Q, ⟨toTheoryHom_liftHom Q, ?_⟩, ?_⟩
  · intro X n j s
    exact liftApp_arity_apply Q j s
  · intro p hp
    exact toTheoryHom_injective (hp.1.trans (toTheoryHom_liftHom Q).symm)

instance theoryFunctor_full : theoryFunctor.{u}.Full where
  map_surjective {X Y} := by
    have : PreservesFilteredColimits (X.obj : Type u ⥤ Type u) := X.property
    intro Q
    exact ⟨ObjectProperty.homMk (liftHom Q), toTheoryHom_liftHom Q⟩

instance theoryFunctor_faithful : theoryFunctor.{u}.Faithful where
  map_injective {X Y} := by
    have : PreservesFilteredColimits (X.obj : Type u ⥤ Type u) := X.property
    intro p q h
    apply InducedCategory.hom_ext
    exact toTheoryHom_injective h

theorem theoryFunctor_fullyFaithful : TheoryFunctorFullyFaithful.{u} :=
  ⟨theoryFunctor_full, theoryFunctor_faithful⟩

end UniversalAlgebra.FiniteTheoryMonadMorphisms
