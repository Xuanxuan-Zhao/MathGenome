import Mathlib.CategoryTheory.Shift.Adjunction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Pretriangulated
universe u v
noncomputable section
set_option maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaDerived
@[reducible] def sections : Specs.GeoVolumeTwo.EtaDerived.sectionsType.{u} := @GeoVolumeTwo.Etale.Derived.sections.{u}
@[reducible] def RGamma : Specs.GeoVolumeTwo.EtaDerived.RGammaType.{u} := @GeoVolumeTwo.Etale.Derived.RGamma.{u}
@[reducible] def H : Specs.GeoVolumeTwo.EtaDerived.HType.{u} := @GeoVolumeTwo.Etale.Derived.H.{u}
@[reducible] def push : Specs.GeoVolumeTwo.EtaDerived.pushType.{u} := @GeoVolumeTwo.Etale.Derived.push.{u}
@[reducible] def Rq : Specs.GeoVolumeTwo.EtaDerived.RqType.{u} := @GeoVolumeTwo.Etale.Derived.Rq.{u}
@[reducible] def bc : Specs.GeoVolumeTwo.EtaDerived.bcType.{u} := @GeoVolumeTwo.Etale.Derived.System.bc.{u}

theorem detection : Specs.GeoVolumeTwo.EtaDerived.detection.{u,v} :=
  fun _ _ _ _ _ f => DerivedCategory.Plus.isIso_iff f

theorem boundaries : Specs.GeoVolumeTwo.EtaDerived.boundaries.{u,v} := by
  intro C D _ _ _ _ F G _ _ a _ T T' φ n
  let ψ : F.mapTriangle.obj T' ⟶ G.mapTriangle.obj T' :=
    { hom₁ := a.app _
      hom₂ := a.app _
      hom₃ := a.app _
      comm₁ := a.naturality _
      comm₂ := a.naturality _
      comm₃ := by
        dsimp
        simp only [Category.assoc, NatTrans.shift_app_comm a (1 : ℤ) T'.obj₁,
          NatTrans.naturality_assoc] }
  exact (homologyFunctor D 0).homologySequenceδ_naturality (F.mapTriangle.map φ ≫ ψ) n _ rfl

lemma triangle_eq {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C} (s : S.ShortExact) :
    ι.mapTriangle.obj (triangle s) = s.singleTriangle := by
  simp only [triangle, Functor.mapTriangle_obj, Triangle.mk_mor₃, Triangle.mk_obj₁, Functor.map_preimage,
    Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
  rfl

theorem exactness : Specs.GeoVolumeTwo.EtaDerived.exactness.{u,v} := by
  intro C _ _
  refine ⟨?_, ?_, ?_⟩
  · intro S s
    change ι.mapTriangle.obj (triangle s) ∈ distTriang _
    rw [triangle_eq]
    exact s.singleTriangle_distinguished
  · intro S T s t f
    refine ⟨{ hom₁ := (singleFunctor C 0).map f.τ₁
              hom₂ := (singleFunctor C 0).map f.τ₂
              hom₃ := (singleFunctor C 0).map f.τ₃
              comm₁ := by simp [triangle, ← Functor.map_comp, f.comm₁₂]
              comm₂ := by simp [triangle, ← Functor.map_comp, f.comm₂₃]
              comm₃ := ?_ }, rfl, rfl, rfl⟩
    apply ι.map_injective
    simp only [triangle, Triangle.mk_mor₃, Functor.map_comp, Functor.map_preimage,
      Category.assoc]
    erw [← (ι.commShiftIso (1 : ℤ)).inv.naturality ((singleFunctor C 0).map f.τ₁),
      ← Category.assoc, ← Category.assoc]
    exact congrArg (fun z => z ≫ (ι.commShiftIso (1 : ℤ)).inv.app ((singleFunctor C 0).obj T.X₁))
      (ShortComplex.ShortExact.singleTriangle.map s t f).comm₃
  · intro D _ _ F _ _ T hT n
    have h := F.map_distinguished T hT
    let L := homologyFunctor D 0
    exact ⟨⟨_, L.homologySequence_exact₂ _ h n⟩,
      ⟨_, L.homologySequence_exact₃ _ h n _ rfl⟩, ⟨_, L.homologySequence_exact₁ _ h n _ rfl⟩⟩

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]

omit [EnoughInjectives D] in
lemma unitIso (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C)
    [∀ n, Injective (K.obj.X n)] : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  simp only [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance
open Functor
omit [EnoughInjectives C] [EnoughInjectives D] in
lemma shiftCompRaw {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
    (e : F ⋙ G ⟶ J) : NatTrans.CommShift
    (show F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ) ⟶
      J.mapHomologicalComplex (.up ℤ) from e.mapHomologicalComplex _) ℤ := by
  constructor
  intro a
  ext K n
  simp only [NatTrans.comp_app, commShiftIso_comp_hom_app, whiskerRight_app,
    whiskerLeft_app, HomologicalComplex.comp_f, mapHomologicalComplex_map_f,
    mapHomologicalComplex_commShiftIso_hom_app_f, Category.comp_id]
  erw [G.map_id, Category.id_comp, Category.id_comp]
  rfl


omit [EnoughInjectives C] [EnoughInjectives D] in
lemma shiftComp {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]
    (e : F ⋙ G ⟶ J) : NatTrans.CommShift (show F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ⟶ J.mapCochainComplexPlus from e.mapCochainComplexPlus) ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι E) ?_
  have := shiftCompRaw e
  let τ : F.mapHomologicalComplex (.up ℤ) ⋙ G.mapHomologicalComplex (.up ℤ) ⟶
      J.mapHomologicalComplex (.up ℤ) := e.mapHomologicalComplex _
  let t := (Functor.associator F.mapCochainComplexPlus G.mapCochainComplexPlus
      (CochainComplex.Plus.ι E)).hom ≫
    whiskerLeft _ G.mapCochainComplexPlusCompι.hom ≫ (Functor.associator _ _ _).inv ≫
    whiskerRight F.mapCochainComplexPlusCompι.hom _ ≫ (Functor.associator _ _ _).hom ≫
    whiskerLeft _ τ ≫ J.mapCochainComplexPlusCompι.inv
  have eq : whiskerRight (show F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ⟶
      J.mapCochainComplexPlus from e.mapCochainComplexPlus) (CochainComplex.Plus.ι E) = t := by
    ext K n
    simp [t, τ]
  rw [eq]
  unfold t
  infer_instance

lemma compIso {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E}
    [F.Additive] [G.Additive] [J.Additive] [F.PreservesInjectiveObjects] (e : F ⋙ G ≅ J) :
    IsIso (comparison e) ∧ NatTrans.CommShift (comparison e) ℤ := by
  constructor
  · rw [NatTrans.isIso_iff_isIso_app]
    intro X
    obtain ⟨n, hn⟩ := X.property
    have := (X.isGE_ι_obj_iff n).mp hn
    obtain ⟨L, _, ⟨i⟩⟩ := exists_injective_nonempty_iso X n
    rw [← NatTrans.isIso_app_iff_of_iso _ i]
    let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
    have (m : ℤ) : Injective ((F.mapCochainComplexPlus.obj K).obj.X m) :=
      F.injective_obj_of_injective (L.obj.X m).property
    unfold comparison
    apply Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
    · infer_instance
    · infer_instance
    · exact unitIso G (F.mapCochainComplexPlus.obj K)
  · unfold comparison
    have := shiftComp e.hom
    infer_instance

omit [EnoughInjectives D] in
lemma exactUnit (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] :
    IsIso L.rightDerivedFunctorPlusUnit := by
  apply Functor.isIso_of_isRightDerivedFunctor_of_inverts
    (W := CochainComplex.Plus.quasiIso C) L.rightDerivedFunctorPlus
  intro K K' f hf
  apply Localization.inverts Q (CochainComplex.Plus.quasiIso D)
  rw [CochainComplex.Plus.quasiIso_iff] at hf ⊢
  change QuasiIso ((L.mapHomologicalComplex _).map f.hom)
  infer_instance
variable {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]

def complexAdj (a : L ⊣ R) : L.mapCochainComplexPlus ⊣ R.mapCochainComplexPlus where
  unit := a.unit.mapCochainComplexPlus
  counit := a.counit.mapCochainComplexPlus
  left_triangle_components K := by
    ext n
    exact a.left_triangle_components (K.obj.X n)
  right_triangle_components K := by
    ext n
    exact a.right_triangle_components (K.obj.X n)

open Functor
omit [EnoughInjectives D] in
lemma postDerived (F : C ⥤ D) [F.Additive] {B : Type*} [Category* B] (G : DerivedCategory.Plus D ⥤ B) :
    (derive F ⋙ G).IsRightDerivedFunctor
      (whiskerRight F.rightDerivedFunctorPlusUnit G ≫ (Functor.associator _ _ _).hom)
      (CochainComplex.Plus.quasiIso C) := by
  have h : (CochainComplex.Plus.localizerMorphism C).Derives
      (F.mapCochainComplexPlus ⋙ Q ⋙ G) := by
    intro X Y f hf
    have := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F f hf
    dsimp at this
    exact @Functor.map_isIso _ _ _ _ _ _ G _ this
  apply h.isRightDerivedFunctor_of_isIso
  intro K
  dsimp
  infer_instance

omit [EnoughInjectives C] [EnoughInjectives D] in
lemma adjShift (a : L ⊣ R) :
    NatTrans.CommShift (complexAdj a).unit ℤ := by
  refine NatTrans.CommShift.of_comp_faithful (CochainComplex.Plus.ι C) ?_
  let τ : 𝟭 (CochainComplex C ℤ) ⟶ L.mapHomologicalComplex (.up ℤ) ⋙
      R.mapHomologicalComplex (.up ℤ) := a.unit.mapHomologicalComplex _
  have : NatTrans.CommShift τ ℤ := by
    constructor
    intro m
    ext K n
    simp only [NatTrans.comp_app, commShiftIso_comp_hom_app, commShiftIso_id_hom_app,
      whiskerRight_app, whiskerLeft_app, HomologicalComplex.comp_f, mapHomologicalComplex_map_f,
      mapHomologicalComplex_commShiftIso_hom_app_f]
    erw [HomologicalComplex.id_f, Category.id_comp, R.map_id, Category.id_comp, Category.comp_id]
    rfl
  let t := (CochainComplex.Plus.ι C).leftUnitor.hom ≫
    (CochainComplex.Plus.ι C).rightUnitor.inv ≫ whiskerLeft _ τ ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight L.mapCochainComplexPlusCompι.inv _ ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ R.mapCochainComplexPlusCompι.inv ≫
    (Functor.associator _ _ _).inv
  have eq : whiskerRight (complexAdj a).unit (CochainComplex.Plus.ι C) = t := by
    ext K n
    simp [t, τ, complexAdj]
  rw [eq]
  unfold t
  infer_instance
end

open Functor
lemma derivedShift {A B X Y : Type*} [Category* A] [Category* B] [Category* X] [Category* Y]
    [HasShift A ℤ] [HasShift B ℤ] [HasShift X ℤ] [HasShift Y ℤ]
    {F : A ⥤ B} {G : B ⥤ A} {P : A ⥤ X} {Q : B ⥤ Y} {L : X ⥤ Y} {R : Y ⥤ X}
    [F.CommShift ℤ] [G.CommShift ℤ] [P.CommShift ℤ] [Q.CommShift ℤ]
    [L.CommShift ℤ] [R.CommShift ℤ] (a : F ⊣ G) [NatTrans.CommShift a.unit ℤ]
    (W : MorphismProperty A) [P.IsLocalization W] [W.IsCompatibleWithShift ℤ]
    (α : F ⋙ Q ≅ P ⋙ L) (β : G ⋙ P ⟶ Q ⋙ R)
    [NatTrans.CommShift α.hom ℤ] [NatTrans.CommShift β ℤ]
    (b : L ⊣ R) (h : ∀ K, b.unit.app (P.obj K) ≫ R.map (α.inv.app K) =
      P.map (a.unit.app K) ≫ β.app (F.obj K)) :
    NatTrans.CommShift b.unit ℤ := by
  have hi := Functor.isRightDerivedFunctor_of_inverts W _ P.rightUnitor
  refine NatTrans.CommShift.of_isRightDerivedFunctor P.rightUnitor.inv
    ((Functor.associator _ _ _).inv ≫ whiskerRight α.hom R ≫ (Functor.associator _ _ _).hom)
    (P.leftUnitor.inv ≫ whiskerRight a.unit P ≫ (Functor.associator _ _ _).hom ≫
      whiskerLeft F β) W ?_
  ext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, rightUnitor_inv_app,
    leftUnitor_inv_app, associator_hom_app, associator_inv_app, Category.id_comp,
    Category.comp_id]
  erw [← h, Category.assoc, ← R.map_comp, Iso.inv_hom_id_app,
    R.map_id, Category.comp_id]

section
variable {C D : Type*} [Category* C] [Category* D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [EnoughInjectives D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
lemma liftAdj (a : L ⊣ R) [PreservesFiniteLimits L] [PreservesFiniteColimits L] :
    ∃ b : derive L ⊣ derive R, compatible a b := by
  have := exactUnit L
  let α := asIso L.rightDerivedFunctorPlusUnit
  let β := R.rightDerivedFunctorPlusUnit
  let W := CochainComplex.Plus.quasiIso C
  let V := CochainComplex.Plus.quasiIso D
  have h₁ := Functor.isLeftDerivedFunctor_of_inverts W (derive L) α.symm
  have h₂ := Functor.isLeftDerivedFunctor_of_inverts W (derive L ⋙ derive R)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight α.symm (derive R))
  have l₁ : (derive L).IsLeftDerivedFunctor α.inv W := h₁
  have l₂ : (derive L ⋙ derive R).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α.inv (derive R)) W := h₂
  have h₃ := postDerived R (derive L)
  have h₅ : (derive R).IsRightDerivedFunctor β V := by unfold β V derive; infer_instance
  let b := (complexAdj a).derived W V α.inv β
  have := adjShift a
  have hα : NatTrans.CommShift α.hom ℤ := inferInstanceAs
    (NatTrans.CommShift L.rightDerivedFunctorPlusUnit ℤ)
  have hβ : NatTrans.CommShift β ℤ := by unfold β; infer_instance
  have h₄ := derivedShift (complexAdj a) W α β b
    ((complexAdj a).derivedη_fac_app W α.inv β)
  have ha := Adjunction.CommShift.mk' b ℤ h₄
  refine ⟨b, inferInstance, h₄, ha.commShift_counit, ?_⟩
  intro K
  rw [show b.counit = (complexAdj a).derivedε V α.inv β from rfl]
  erw [Adjunction.derivedε_fac_app]
  exact (Iso.hom_inv_id_app_assoc α _ _)
end

theorem composite : Specs.GeoVolumeTwo.EtaDerived.composite.{u,v} := by
  intro C D E _ _ _ _ _ _ _ _ F G J _ _ _ _ e
  exact compIso e

section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    (c : continuousChange.{u})

abbrev topObj (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

def globalIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    direct A c f ⋙ Derived.sections A Y ≅ Derived.sections A X := by
  let e : (change f).obj (topObj Y) ≅ topObj X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 Y) f)) (by
      change pullback.snd (𝟙 Y) f ≫ 𝟙 X = pullback.snd (𝟙 Y) f
      rw [Category.comp_id])
  exact NatIso.ofComponents (fun F => F.obj.mapIso e.symm.op)
    (fun {F G} t => t.hom.naturality _ |>.symm)

lemma additiveLex {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [PreservesFiniteLimits F] : F.Additive :=
  Functor.additive_of_preserves_binary_products F

lemma makeSystem (laws : imageLaws A) : Nonempty (Derived.System A c) := by
  obtain ⟨a⟩ := laws.1 c
  have lex {X Y : Scheme.{u}} (f : X ⟶ Y) := (laws.2.1 f).1
  have inj {X Y : Scheme.{u}} (f : X ⟶ Y) :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (a f)
  have add {X Y : Scheme.{u}} (f : X ⟶ Y) :=
    additiveLex (inverseImage A f)
  have lift {X Y : Scheme.{u}} (f : X ⟶ Y) := by
    have := (laws.2.1 f).2.1
    exact liftAdj (a f)
  exact ⟨⟨a, lex, inj, add, fun f => (lift f).choose, fun f => (lift f).choose_spec,
    fun f g k w => (compIso (directComp A c f g k w)).1, fun f => ⟨globalIso A c f⟩⟩⟩
end

theorem systems : Specs.GeoVolumeTwo.EtaDerived.systems.{u} :=
  ⟨EtaImages.continuity.1, fun _ => inferInstance, fun _ _ _ => inferInstance,
    fun c => ⟨makeSystem _ c EtaImages.groups.1, fun R _ =>
      makeSystem _ c (EtaImages.modules R).1⟩⟩

section
variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  {F : C ⥤ D} {G : D ⥤ E} {J : C ⥤ E} [F.Additive] [G.Additive] [J.Additive]

omit [EnoughInjectives E] in
@[reassoc]
lemma comparison_app (e : F ⋙ G ≅ J) (K : CochainComplex.Plus C) :
    J.rightDerivedFunctorPlusUnit.app K ≫ (comparison e).app (Q.obj K) =
    Q.map (e.inv.mapCochainComplexPlus.app K) ≫
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      (derive G).map (F.rightDerivedFunctorPlusUnit.app K) := by
  unfold comparison
  exact Functor.comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 950000 in
lemma comparison_assoc {H : E ⥤ B} {I : D ⥤ B} {M : C ⥤ B}
    [H.Additive] [I.Additive] [M.Additive]
    (e : F ⋙ G ≅ J) (d : G ⋙ H ≅ I) (b : J ⋙ H ≅ M) (a : F ⋙ I ≅ M)
    (h : ∀ X, b.inv.app X ≫ H.map (e.inv.app X) =
      a.inv.app X ≫ d.inv.app (F.obj X)) (X : DerivedCategory.Plus C) :
    (comparison b).app X ≫ (derive H).map ((comparison e).app X) =
    (comparison a).app X ≫ (comparison d).app ((derive F).obj X) := by
  suffices comparison b ≫ whiskerRight (comparison e) (derive H) ≫
      (Functor.associator _ _ _).hom = comparison a ≫ whiskerLeft (derive F) (comparison d) by
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
      associator_hom_app, Category.comp_id] using NatTrans.congr_app this X
  apply Functor.rightDerived_ext _ M.rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    Category.comp_id, comparison_app_assoc]
  rw [← (derive H).map_comp (J.rightDerivedFunctorPlusUnit.app K) ((comparison e).app (Q.obj K)), comparison_app]
  simp only [Functor.map_comp]
  have hn := H.rightDerivedFunctorPlusUnit.naturality (e.inv.mapCochainComplexPlus.app K)
  have hd := (comparison d).naturality (F.rightDerivedFunctorPlusUnit.app K)
  simp only [Functor.comp_map, Functor.comp_obj] at hn hd
  rw [← reassoc_of% hn, hd, comparison_app_assoc]
  simp only [← Functor.map_comp_assoc]
  have hh : b.inv.mapCochainComplexPlus.app K ≫
      H.mapCochainComplexPlus.map (e.inv.mapCochainComplexPlus.app K) =
      a.inv.mapCochainComplexPlus.app K ≫ d.inv.mapCochainComplexPlus.app
        (F.mapCochainComplexPlus.obj K) := by
    ext n
    exact h (K.obj.X n)
  rw [hh]
  rfl
end

lemma mateShift {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [HasShift B ℤ] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    {L : B ⥤ C} {R : C ⥤ B} {M : D ⥤ E} {S : E ⥤ D}
    {G : B ⥤ D} {H : C ⥤ E}
    [L.CommShift ℤ] [R.CommShift ℤ] [M.CommShift ℤ] [S.CommShift ℤ]
    [G.CommShift ℤ] [H.CommShift ℤ]
    (a : L ⊣ R) (b : M ⊣ S) (α : TwoSquare R H G S)
    (ha : NatTrans.CommShift a.unit ℤ) (hb : NatTrans.CommShift b.counit ℤ)
    (hα : NatTrans.CommShift α ℤ) :
    NatTrans.CommShift ((mateEquiv a b).symm α) ℤ := by
  dsimp only [mateEquiv, Equiv.coe_fn_symm_mk]
  infer_instance
section

variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]
    {c : continuousChange.{u}} (s : Derived.System A c)
open TwoSquare
include s in
/-- Composing with global sections uses the same injective resolution as direct image. -/
def globalComposition {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Derived.RGamma A X ≅ Derived.push A c f ⋙ Derived.RGamma A Y := by
  have := s.inj f
  have := (compIso (globalIso A c f)).1
  exact asIso (comparison (globalIso A c f))

/-- Transposing the comparison along the new vertical map gives precisely the
pullback of the original counit after identifying the two composite pullbacks. -/
lemma bc_counit {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g)
    (K : DerivedCategory.Plus (Sh X A)) :
    (s.pull q).map ((s.bc w).app K) ≫ (s.derivedAdj q).counit.app ((s.pull p).obj K) =
    ((conjugateIsoEquiv ((s.derivedAdj f).comp (s.derivedAdj p))
      ((s.derivedAdj g).comp (s.derivedAdj q))).symm
      (s.comp p f _ rfl ≪≫ (s.comp q g _ w).symm)).hom.app ((Derived.push A c f).obj K) ≫
      (s.pull p).map ((s.derivedAdj f).counit.app K) := by
  have h := mateEquiv_counit (s.derivedAdj f) (s.derivedAdj q)
    ((mateEquiv (s.derivedAdj f) (s.derivedAdj q)).symm (s.bc w)) K
  rw [Equiv.apply_symm_apply] at h
  unfold Derived.System.bc at h
  rw [iterated_mateEquiv_conjugateEquiv_symm] at h
  exact h

lemma compApp {U V W Z : Scheme.{u}}
    (p : U ⟶ V) (f : V ⟶ W) (g : W ⟶ Z) (F : DerivedCategory.Plus (Sh U A))
    (b : U ⟶ W) (d : V ⟶ Z) (e : U ⟶ Z)
    (wb : b = p ≫ f) (wd : d = f ≫ g) (we : e = p ≫ d) :
    (Derived.push A c g).map ((s.comp p f b wb).hom.app F) ≫
      (s.comp b g e (by rw [we, wb, wd, Category.assoc])).hom.app F =
    (s.comp f g d wd).hom.app ((Derived.push A c p).obj F) ≫
      (s.comp p d e we).hom.app F := by
  have u : e = b ≫ g := by rw [we, wb, wd, Category.assoc]
  apply (Iso.inv_eq_inv (((Derived.push A c g).mapIso ((s.comp p f b wb).app F)) ≪≫
      (s.comp b g e u).app F) (((s.comp f g d wd).app ((Derived.push A c p).obj F)) ≪≫
      (s.comp p d e we).app F)).mp
  refine comparison_assoc (directComp A c p f b wb) (directComp A c f g d wd)
    (directComp A c b g e u) (directComp A c p d e we) (fun X => ?_) F
  exact (Iso.inv_eq_inv (((direct A c g).mapIso ((directComp A c p f b wb).app X)) ≪≫
    (directComp A c b g e u).app X) (((directComp A c f g d wd).app ((direct A c p).obj X)) ≪≫
    (directComp A c p d e we).app X)).mpr (EtaImages.compApp A c p f g X b d e wb wd we)

lemma bcShift {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g) :
    NatTrans.CommShift (s.bc w) ℤ := by
  have shift {U V T : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ T) (k : U ⟶ T) (h : k = a ≫ b) :
      NatTrans.CommShift (s.comp a b k h).inv ℤ := by
    have := s.inj a
    exact (compIso (directComp A c a b k h)).2
  have sh : NatTrans.CommShift (s.comp p f _ rfl).hom ℤ := by
    have := shift p f _ rfl
    have hs : NatTrans.CommShift (s.comp p f _ rfl).symm.hom ℤ := this
    exact NatTrans.CommShift.of_iso_inv (s.comp p f _ rfl).symm ℤ
  have := shift q g _ w
  refine mateShift _ _ _ (s.law p).2.1 (s.law g).2.2.1 ?_
  exact NatTrans.CommShift.comp _ _ ℤ

set_option maxHeartbeats 1400000 in
lemma rectangles : s.rectangles := by
  intro U V W X Y Z p f q g h k m w v r
  unfold Derived.System.bc
  constructor
  · apply (mateEquiv (s.derivedAdj p) (s.derivedAdj m)).injective
    rw [mateEquiv_vcomp, EtaImages.mateSides, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext K
    simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
      NatTrans.comp_app, associator_hom_app, associator_inv_app,
      Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp, Category.assoc]
    have u : p ≫ f ≫ h = q ≫ g ≫ h := by rw [← Category.assoc, w, Category.assoc]
    have left := compApp s p f h K _ _ _ rfl rfl rfl
    have mid := compApp s q g h K _ _ _ w rfl u
    have right := compApp s q k m K _ _ _ rfl v u
    apply (cancel_mono ((Derived.push A c m).map ((s.comp q k _ rfl).hom.app K) ≫
      (s.comp (q ≫ k) m _ r).hom.app K)).mp
    simp only [Category.assoc]
    conv_rhs => simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id,
      Category.id_comp, Iso.inv_hom_id_app_assoc, Category.comp_id]
    rw [right, Iso.inv_hom_id_app_assoc, ← mid]
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id, (Derived.push A c m).map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
    exact left
  · apply (mateEquiv ((s.derivedAdj k).comp (s.derivedAdj q))
      ((s.derivedAdj h).comp (s.derivedAdj f))).injective
    rw [mateEquiv_hcomp, conjugateEquiv_mateEquiv_vcomp _ (s.derivedAdj (q ≫ k)),
      mateEquiv_conjugateEquiv_vcomp _ (s.derivedAdj (f ≫ h))]
    simp only [Equiv.apply_symm_apply, Derived.System.pullComp,
      conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_symm_apply_inv]
    apply NatTrans.ext
    funext K
    simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
      NatTrans.comp_app, associator_hom_app, associator_inv_app,
      Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.map_comp, Category.assoc]
    have u : (q ≫ k) ≫ m = q ≫ k ≫ m := Category.assoc ..
    have left := compApp s p f h K _ _ _ w.symm rfl r.symm
    have mid := compApp s q g h K _ _ _ rfl v.symm u
    have right := compApp s q k m K _ _ _ rfl rfl u
    apply (cancel_mono ((Derived.push A c h).map ((s.comp p f _ w.symm).hom.app K) ≫
      (s.comp (q ≫ g) h ((q ≫ k) ≫ m) (by rw [u, ← v, Category.assoc])).hom.app K)).mp
    simp only [Category.assoc]
    conv_lhs => simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [left, mid]
    simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact right.symm
end

theorem squares : Specs.GeoVolumeTwo.EtaDerived.squares.{u} := by
  intro A _ _ _ _ _ c s
  exact ⟨rectangles s, fun w => bcShift s w⟩
end GeoVolumeTwo.EtaDerived
