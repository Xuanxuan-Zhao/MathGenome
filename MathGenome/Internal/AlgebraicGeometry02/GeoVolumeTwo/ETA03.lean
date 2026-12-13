import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHensel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.ETA03

lemma higherZero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℕ) (hn : 0 < n) (M : C) :
    IsZero ((higher F n).obj M) := by
  let K : CochainComplex.Plus C :=
    ⟨(CochainComplex.singleFunctor C 0).obj M, ⟨0, inferInstance⟩⟩
  have := EtaDerived.exactUnit F
  let e := (homologyFunctor D n).mapIso (asIso (F.rightDerivedFunctorPlusUnit.app K))
  let t := DerivedCategory.Q.mapIso
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app M)
  exact (isZero_homology_of_isLE ((singleFunctor D 0).obj (F.obj M)) 0 n
    (by omega)).of_iso (e.symm ≪≫ (DerivedCategory.homologyFunctor D n).mapIso t)

variable {W X S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

def liftEquiv {p : W ⟶ X} {q : W ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (h : IsPullback p q f g) (t : Point T Ω) :
    Lifts q t ≃ Lifts f (t ≫ g) where
  toFun x := ⟨x.val ≫ p, by rw [Category.assoc, h.w, ← Category.assoc, x.property]⟩
  invFun y := ⟨h.lift y.val t y.property, by simp⟩
  left_inv x := Subtype.ext (h.hom_ext (by simp) (by simp [x.property]))
  right_inv y := Subtype.ext (by simp)


abbrev geom (S : Scheme.{u}) (x : S) : Point S (AlgebraicClosure (S.residueField x)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x)
    (AlgebraicClosure (S.residueField x)))) ≫ S.fromSpecResidueField x

lemma cover (S : Scheme.{u}) : (⋃ x, Set.range (geom S x)) = Set.univ := by
  ext x
  exact iff_of_true (Set.mem_iUnion.mpr ⟨x, default, by rw [geom, Scheme.Hom.comp_apply]; exact S.fromSpecResidueField_apply x _⟩) (Set.mem_univ x)

section
variable (A : Type (u+1)) [Category.{u} A] [Abelian A] [HasColimitsOfSize.{u,u} A]
  [HasLimitsOfSize.{u,u} A] [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A]
  [∀ Y : Scheme.{u}, EnoughInjectives (Sh Y A)]

abbrev fiber (s : Point S Ω) : Sh S A ⥤ A := (Scheme.pointSmallEtale s).sheafFiber

def Detect : Prop := ∀ Y : Scheme.{u},
  JointlyReflectIsomorphisms (fun y : Y => fiber A (geom Y y))

def StalkSum : Prop := ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] {K : Type u} [Field K] [IsAlgClosed K] (s : Point S K),
    Nonempty (direct A c f ⋙ fiber A s ≅ ∐ fun x : Lifts f s => fiber A x.val)

omit [Abelian A] [HasLimitsOfSize.{u,u} A] [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A]
  [∀ Y : Scheme.{u}, EnoughInjectives (Sh Y A)] in
lemma sumColimits {C : Type (u+1)} [Category.{u+1} C] {ι : Type u}
    (P : ι → C ⥤ A) [∀ i, PreservesFiniteColimits (P i)] :
    PreservesFiniteColimits (∐ P) := by
  have : PreservesFiniteColimits (Discrete.functor P).flip :=
    preservesFiniteColimits_of_evaluation _ (fun i => inferInstanceAs (PreservesFiniteColimits (P i.as)))
  exact preservesFiniteColimits_of_natIso (colimitIsoFlipCompColim (Discrete.functor P)).symm

omit [Abelian A] [∀ Y : Scheme.{u}, EnoughInjectives (Sh Y A)] in
lemma rightExact (hd : Detect A) (hs : StalkSum A) (c : continuousChange.{u})
    (f : X ⟶ S) [IsFinite f] : PreservesFiniteColimits (direct A c f) := by
  have h (x : S) : PreservesFiniteColimits (direct A c f ⋙ fiber A (geom S x)) := by
    obtain ⟨e⟩ := hs c f (geom S x)
    have := sumColimits A (fun y : Lifts f (geom S x) => fiber A y.val)
    exact preservesFiniteColimits_of_natIso e.symm
  refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {b} hb => ⟨?_⟩⟩⟩⟩
  exact (hd S).jointlyReflectsColimit (fun i =>
    isColimitOfPreserves (direct A c f ⋙ fiber A (geom S i)) hb)

def StalkChange : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (a : Adjoints A c) {W T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ T} {g : T ⟶ S}
    (h : IsPullback p q f g) (F : Sh X A) (t : T),
    IsIso ((fiber A (geom T t)).map ((Etale.baseChange (c := c) a h.w).app F))

lemma finiteImagesOfStalks (hd : Detect A) (hs : StalkSum A) (hb : StalkChange A) :
    Specs.GeoVolumeTwo.ETA03.finiteImages A := by
  intro c X S f hf
  have := (EtaImages.adjoints A c f).isRightAdjoint
  have := rightExact A hd hs c f
  refine ⟨inferInstance, inferInstance, higherZero (direct A c f), ?_⟩
  intro a W T p q g h
  have : ∀ F, IsIso ((Etale.baseChange (c := c) a h.w).app F) :=
    fun F => ((hd T).isIso_iff _).mpr (hb c f a h F)
  exact NatIso.isIso_of_isIso_app _
end

lemma detectAb : Detect AddCommGrpCat.{u} := by
  intro S
  constructor
  intro F G f h
  exact (EtaStalk.isoAbFamily S _ (geom S) (cover S) f).mpr h

lemma detectMod (R : Type u) [CommRing R] : Detect (ModuleCat.{u} R) := by
  intro S
  constructor
  intro F G f h
  exact (EtaStalk.isoModFamily S R _ (geom S) (cover S) f).mpr h


/-- A morphism compatible with a bijection on factors and isomorphisms
on each factor is itself invertible, including the empty product case. -/
lemma productComparison {A : Type*} [Category* A] [HasProducts.{u} A]
    {I J : Type u} (e : J ≃ I) (P : I → A) (Q : J → A)
    {M N : A} (m : M ⟶ N) (r : ∀ i, M ⟶ P i) (s : ∀ j, N ⟶ Q j)
    [IsIso (Pi.lift r)] [IsIso (Pi.lift s)]
    (a : ∀ j, P (e j) ⟶ Q j) [∀ j, IsIso (a j)]
    (w : ∀ j, m ≫ s j = r (e j) ≫ a j) : IsIso m := by
  have hw : m ≫ Pi.lift s = Pi.lift r ≫ (Pi.reindex e P).inv ≫
      Limits.Pi.map (f := P ∘ e) (g := Q) a := by
    apply Pi.hom_ext
    intro j
    simp only [Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.reindex_inv_π_assoc, Pi.lift_comp_π_assoc, w]
  rw [← isIso_comp_right_iff m (Pi.lift s), hw]
  infer_instance

section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    (c : continuousChange.{u}) (f : X ⟶ S) (s : Point S Ω) (x : Lifts f s)

def liftedGerm (U : S.Etale) (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    (Scheme.pointSmallEtale x.val).fiber.obj ((change f).obj U) :=
  Over.homMk (pullback.lift u.left x.val ((Over.w u).trans x.property.symm)) (by simp [change])

lemma liftedGerm_map {U V : S.Etale} (i : U ⟶ V)
    (u : (Scheme.pointSmallEtale s).fiber.obj U) :
    (Scheme.pointSmallEtale x.val).fiber.map ((change f).map i) (liftedGerm f s x U u) =
      liftedGerm f s x V ((Scheme.pointSmallEtale s).fiber.map i u) := by
  apply Over.OverMorphism.ext
  change (liftedGerm f s x U u).left ≫ ((change f).map i).left = _
  apply pullback.hom_ext <;> simp [liftedGerm, change]

def projection (F : Sh X A) :
    (fiber A s).obj ((direct A c f).obj F) ⟶ (fiber A x.val).obj F :=
  (Scheme.pointSmallEtale s).presheafFiberDesc (P := ((direct A c f).obj F).obj)
    (fun U u => (Scheme.pointSmallEtale x.val).toPresheafFiber _ (liftedGerm f s x U u) F.obj)
    (by
      intro U V i u
      exact ((Scheme.pointSmallEtale x.val).toPresheafFiber_w ((change f).map i)
        (liftedGerm f s x U u) F.obj).trans (by rw [liftedGerm_map]))
end

lemma sumOfProduct {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {C : Type (u+1)} [Category.{u+1} C] {I : Type u} [Finite I]
    (G : C ⥤ A) (P : I → C ⥤ A) (r : ∀ i, G ⟶ P i)
    (h : ∀ F : C, IsIso (Pi.lift (f := fun i => (P i).obj F) (fun i => (r i).app F))) :
    Nonempty (G ≅ ∐ P) := by
  have hi (F : C) : IsIso ((Pi.lift r).app F) := by
    let E := (evaluation C A).obj F
    have w : (Pi.lift r).app F ≫ piComparison E P =
        Pi.lift (f := fun i => (P i).obj F) (fun i => (r i).app F) := by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc, piComparison_comp_π]
      erw [Pi.lift_comp_π]
      exact NatTrans.congr_app (Pi.lift_comp_π r i) F
    rw [← isIso_comp_right_iff _ (piComparison E P), w]
    exact h F
  have : IsIso (Pi.lift r) := NatIso.isIso_of_isIso_app _
  let := Fintype.ofFinite I
  have := HasBiproduct.of_hasProduct P
  exact ⟨asIso (Pi.lift r) ≪≫ (biproduct.isoProduct P).symm ≪≫ biproduct.isoCoproduct P⟩

section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    (c : continuousChange.{u}) (f : X ⟶ S) (s : Point S Ω) (x : Lifts f s)

def projectionNat : direct A c f ⋙ fiber A s ⟶ fiber A x.val where
  app := projection A c f s x
  naturality := by
    intro F G u
    apply (Scheme.pointSmallEtale s).presheafFiber_hom_ext
    intro U y
    change _ ≫ (Scheme.pointSmallEtale s).presheafFiber.map ((direct A c f).map u).hom ≫
      projection A c f s x G = _ ≫ projection A c f s x F ≫
      (Scheme.pointSmallEtale x.val).presheafFiber.map u.hom
    simp only [projection, GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
      GrothendieckTopology.Point.toPresheafFiber_naturality]
    rfl
end

section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [HasLimitsOfSize.{u,u} A]

def StalkProduct : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] {K : Type u} [Field K] [IsAlgClosed K] (s : Point S K),
    Finite (Lifts f s) ∧ ∀ F : Sh X A,
      IsIso (Pi.lift (f := fun x : Lifts f s => (fiber A x.val).obj F)
        (fun x => projection A c f s x F))

lemma stalkSumOfProduct [Abelian A] (h : StalkProduct A) : StalkSum A := by
  intro c X S f hf K _ _ s
  obtain ⟨hfin, hpi⟩ := h c f s
  exact sumOfProduct (direct A c f ⋙ fiber A s) (fun x : Lifts f s => fiber A x.val)
    (projectionNat A c f s) hpi
end

section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A]

def unitFiber {c : continuousChange.{u}} (a : Adjoints A c)
    (f : X ⟶ S) (x : Point X Ω) (F : Sh S A) :
    (fiber A (x ≫ f)).obj F ⟶ (fiber A x).obj ((inverseImage A f).obj F) :=
  (fiber A (x ≫ f)).map ((a f).unit.app F) ≫
    projection A c f (x ≫ f) ⟨x,rfl⟩ _

def UnitLaw : Prop :=
  ∀ (c : continuousChange.{u}) (a : Adjoints A c) {X S : Scheme.{u}} (f : X ⟶ S)
    {K : Type u} [Field K] [IsAlgClosed K] (x : Point X K) (F : Sh S A),
    IsIso (unitFiber A (c := c) a f x F)

def SquareLaw : Prop :=
  ∀ (c : continuousChange.{u}) (a : Adjoints A c) {W X T S : Scheme.{u}}
    {p : W ⟶ X} {q : W ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (h : IsPullback p q f g) (F : Sh X A) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Point T K) (y : Lifts q t),
    unitFiber A (c := c) a g t ((direct A c f).obj F) ≫
      (fiber A t).map ((Etale.baseChange (c := c) a h.w).app F) ≫
      projection A c q t y ((inverseImage A p).obj F) =
    projection A c f (t ≫ g) (liftEquiv h t y) F ≫ unitFiber A (c := c) a p y.val F

variable [HasLimitsOfSize.{u,u} A]
lemma stalkChangeOfProduct (hs : StalkProduct A) (hu : UnitLaw A) (hw : SquareLaw A) :
    StalkChange A := by
  intro c X S f hf a W T p q g h F z
  let t := geom T z
  have : IsFinite q := MorphismProperty.of_isPullback h hf
  let u := unitFiber A (c := c) a g t ((direct A c f).obj F)
  have : IsIso u := hu c a g t _
  rw [← isIso_comp_left_iff u]
  refine @productComparison A _ _ _ _ (liftEquiv h t)
    (fun x => (fiber A x.val).obj F)
    (fun y => (fiber A y.val).obj ((inverseImage A p).obj F)) _ _ _
    (fun x => projection A c f (t ≫ g) x F)
    (fun y => projection A c q t y ((inverseImage A p).obj F))
    ((hs c f (t ≫ g)).2 F) ((hs c q t).2 ((inverseImage A p).obj F))
    (fun y => unitFiber A (c := c) a p y.val F) (fun y => hu c a p y.val F) ?_
  intro y
  rw [Category.assoc u]
  exact hw c a h F t y
end

section
variable (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    (c : continuousChange.{u})

@[reassoc]
lemma projNat (f : X ⟶ S) (s : Point S Ω) (x : Lifts f s) {F G : Sh X A} (u : F ⟶ G) :
    (fiber A s).map ((direct A c f).map u) ≫ projection A c f s x G =
      projection A c f s x F ≫ (fiber A x.val).map u :=
  (projectionNat A c f s x).naturality u

lemma projComp (p : W ⟶ X) (f : X ⟶ S) (k : W ⟶ S) (w : k = p ≫ f)
    (s : Point S Ω) (x : Lifts f s) (y : Lifts p x.val) (F : Sh W A) :
    (fiber A s).map ((Etale.directComp A c p f k w).hom.app F) ≫
      projection A c k s ⟨y.val, by rw [w, ← Category.assoc, y.property, x.property]⟩ F =
    projection A c f s x ((direct A c p).obj F) ≫ projection A c p x.val y F := by
  let E := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) p f k w).hom
  apply (Scheme.pointSmallEtale s).presheafFiber_hom_ext
  intro U u
  change _ ≫ (Scheme.pointSmallEtale s).presheafFiber.map
    ((Etale.directComp A c p f k w).hom.app F).hom ≫ _ = _
  simp only [projection, GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc]
  let z : Lifts k s := ⟨y.val, by rw [w, ← Category.assoc, y.property, x.property]⟩
  simp only [Etale.directComp, Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  change F.obj.map (E.app U).op ≫ (Scheme.pointSmallEtale y.val).toPresheafFiber _
    (liftedGerm k s z U u) F.obj = _
  rw [GrothendieckTopology.Point.toPresheafFiber_w]
  congr 1
  apply Over.OverMorphism.ext
  change (liftedGerm k s z U u).left ≫ (E.app U).left = _
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [liftedGerm,E,change,z,y.property]
  · simp [liftedGerm,E,change,z]
end

lemma squareLaw (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A] : SquareLaw A := by
  intro c a W X T S p q f g h F K _ _ t y
  let B := (Etale.baseChange (c := c) a h.w).app F
  let G := (inverseImage A p).obj F
  let s := t ≫ g
  let x := liftEquiv h t y
  let e := Etale.directComp A c p f _ rfl
  let d := Etale.directComp A c q g _ h.w
  have m : (a g).unit.app ((direct A c f).obj F) ≫ (direct A c g).map B ≫ d.hom.app G =
      (direct A c f).map ((a p).unit.app F) ≫ e.hom.app G := by
    rw [← Category.assoc]
    have hm : (direct A c f).map ((a p).unit.app F) ≫ (e.hom ≫ d.inv).app G =
        (a g).unit.app ((direct A c f).obj F) ≫ (direct A c g).map B :=
      unit_mateEquiv_symm (a p) (a g) (e.hom ≫ d.inv) F
    rw [← hm, NatTrans.comp_app, Category.assoc, Category.assoc, d.inv_hom_id_app,
      Category.comp_id]
  let z : Lifts (p ≫ f) s := ⟨y.val, by rw [h.w, ← Category.assoc, y.property]⟩
  have eq := congrArg (fun l => (fiber A s).map l ≫ projection A c (p ≫ f) s z G) m
  simp only [Functor.map_comp, Category.assoc] at eq
  have hd := projComp A c q g _ h.w s ⟨t,rfl⟩ y G
  have he := projComp A c p f _ rfl s x ⟨y.val,rfl⟩ G
  erw [hd, he, projNat_assoc, projNat_assoc] at eq
  unfold unitFiber
  simp only [Category.assoc]
  exact eq

set_option backward.isDefEq.respectTransparency.types false in
lemma unitLaw (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [HasLimitsOfSize.{u,u} A] [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A] :
    UnitLaw A := by
  intro c a X S f K _ _ x F
  apply isIso_of_coyoneda_map_bijective
  intro M
  let L := (Scheme.pointSmallEtale x).skyscraperSheafAdjunction (A := A)
  let R := (Scheme.pointSmallEtale (x ≫ f)).skyscraperSheafAdjunction (A := A)
  let G := (inverseImage A f).obj F
  let e := (EtaImages.skyIso A f x).app M
  let b := ((L.homEquiv G M).trans ((a f).homEquiv F ((Scheme.pointSmallEtale x).skyscraperSheaf M))).trans
    (Iso.homCongr (Iso.refl F) e)
  rw [← Function.Bijective.of_comp_iff' (R.homEquiv F M).bijective]
  suffices R.homEquiv F M ∘ (fun k => unitFiber A (c := c) a f x F ≫ k) = b from
    this.symm ▸ b.bijective
  funext k
  change R.homEquiv F M (unitFiber A (c := c) a f x F ≫ k) =
    𝟙 F ≫ ((a f).unit.app F ≫ (direct A c f).map (L.homEquiv G M k)) ≫ e.hom
  rw [Category.id_comp]
  ext U
  induction U using Opposite.rec with
  | op U =>
    apply Pi.hom_ext
    intro i
    rw [Category.assoc ((a f).unit.app F)]
    change ((R.homEquiv F M) _).hom.app _ ≫ _ =
      (((a f).unit.app F).hom.app (Opposite.op U) ≫ ((L.homEquiv G M) k).hom.app
        (Opposite.op ((change f).obj U)) ≫ e.hom.hom.app (Opposite.op U)) ≫ _
    erw [GrothendieckTopology.Point.skyscraperSheafAdjunction_homEquiv_apply_hom,
      GrothendieckTopology.Point.skyscraperSheafAdjunction_homEquiv_apply_hom]
    let l := liftedGerm f (x ≫ f) ⟨x,rfl⟩ U
    change ((Scheme.pointSmallEtale (x ≫ f)).skyscraperPresheafHomEquiv (P := F.obj)
      (unitFiber A (c := c) a f x F ≫ k)).app (Opposite.op U) ≫
        Pi.π (fun _ : (Scheme.pointSmallEtale (x ≫ f)).fiber.obj U => M) i =
      (((a f).unit.app F).hom.app (Opposite.op U) ≫
        ((Scheme.pointSmallEtale x).skyscraperPresheafHomEquiv (P := G.obj) k).app
          (Opposite.op ((change f).obj U)) ≫
        Limits.Pi.map' (f := fun _ : (Scheme.pointSmallEtale x).fiber.obj ((change f).obj U) => M)
          (g := fun _ : (Scheme.pointSmallEtale (x ≫ f)).fiber.obj U => M) l (fun _ => 𝟙 M)) ≫ _
    simp only [Category.assoc,
      GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π]
    erw [Pi.map'_comp_π, Category.comp_id, GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π]
    unfold unitFiber
    rw [Category.assoc]
    erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
    unfold projection
    simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc]
    try rfl

lemma finiteImagesOfProduct (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A]
    [∀ Y : Scheme.{u}, EnoughInjectives (Sh Y A)] (hd : Detect A) (hs : StalkProduct A) :
    Specs.GeoVolumeTwo.ETA03.finiteImages A :=
  finiteImagesOfStalks A hd (stalkSumOfProduct A hs)
    (stalkChangeOfProduct A hs (unitLaw A) (squareLaw A))


lemma finiteLifts (f : X ⟶ S) [IsFinite f] {K : Type u} [Field K] [IsAlgClosed K]
    (s : Point S K) : Finite (Lifts f s) := by
  let q := pullback.snd f s
  have ht : (Set.univ : Set (pullback f s).carrier).Finite := by
    simpa using q.finite_preimage (Set.finite_univ (α := (Spec (.of K)).carrier))
  have : Finite (pullback f s).carrier := Set.finite_univ_iff.mp ht
  let e := liftEquiv (IsPullback.of_hasPullback f s) (𝟙 (Spec (.of K)))
  rw [Category.id_comp] at e
  exact Finite.of_equiv _ ((pointEquivClosedPoint q).symm.trans e)

def productFormula (A : Type (u+1)) [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [HasLimitsOfSize.{u,u} A] : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] {K : Type u} [Field K] [IsAlgClosed K] (s : Point S K)
    (F : Sh X A), IsIso (Pi.lift (f := fun x : Lifts f s => (fiber A x.val).obj F)
        (fun x => projection A c f s x F))

lemma groupsOfFormula (h : productFormula AddCommGrpCat.{u}) :
    Specs.GeoVolumeTwo.ETA03.groups.{u} := by
  unfold Specs.GeoVolumeTwo.ETA03.groups
  apply finiteImagesOfProduct AddCommGrpCat.{u} detectAb
  intro c X S f hf K _ _ s
  exact ⟨finiteLifts f s, h c f s⟩

lemma modulesOfFormula (h : ∀ (R : Type u) [CommRing R], productFormula (ModuleCat.{u} R)) :
    Specs.GeoVolumeTwo.ETA03.modules.{u} := by
  intro R _
  apply finiteImagesOfProduct _ (detectMod R)
  intro c X S f hf K _ _ s
  exact ⟨finiteLifts f s, h R c f s⟩
set_option maxHeartbeats 400000
open GrothendieckTopology.Point

lemma moduleFormula (h : productFormula AddCommGrpCat.{u}) (R : Type u) [CommRing R] :
    productFormula (ModuleCat.{u} R) := by
  intro c X S f hf K _ _ s F
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have := (ModuleCat.adj R).isRightAdjoint
  have : X.smallEtaleTopology.HasSheafCompose U := by
    constructor
    intro P hP
    rw [Presheaf.isSheaf_iff_multifork] at hP ⊢
    intro V D
    obtain ⟨l⟩ := hP V D
    have : HasLimit (D.index P).multicospan := ⟨_,l⟩
    have : Small.{u} ((D.index P).multicospan ⋙ forget (ModuleCat.{u} R)).sections := by
      rw [← Types.hasLimit_iff_small_sections]
      infer_instance
    exact ⟨IsLimit.postcomposeHomEquiv (D.multicospanComp U P) _
      (IsLimit.ofIsoLimit (isLimitOfPreserves U l) (D.mapMultifork U P))⟩
  let G := (sheafCompose X.smallEtaleTopology U).obj F
  let P := fun x : Lifts f s => (fiber (ModuleCat.{u} R) x.val).obj F
  let Q := fun x : Lifts f s => (fiber AddCommGrpCat.{u} x.val).obj G
  let e := ((Scheme.pointSmallEtale s).presheafFiberCompIso U).app
    ((direct (ModuleCat.{u} R) c f).obj F).obj
  let d : ∀ x, Q x ≅ U.obj (P x) := fun x =>
    ((Scheme.pointSmallEtale x.val).presheafFiberCompIso U).app F.obj
  let r := fun x : Lifts f s => projection (ModuleCat.{u} R) c f s x F
  let t := fun x : Lifts f s => projection AddCommGrpCat.{u} c f s x G
  have ht : IsIso (Pi.lift (f := Q) t) := h c f s G
  have w : e.hom ≫ U.map (Pi.lift (f := P) r) ≫ piComparison U P =
      Pi.lift (f := Q) t ≫ (Pi.mapIso (g := U.obj ∘ P) d).hom := by
    apply Pi.hom_ext
    intro x
    simp only [Category.assoc, piComparison_comp_π, ← Functor.map_comp,
      Pi.lift_comp_π]
    erw [Pi.mapIso_hom_π, Pi.lift_comp_π_assoc]
    apply (Scheme.pointSmallEtale s).presheafFiber_hom_ext
    intro V v
    erw [toPresheafFiber_presheafFiberCompIso_hom_app_assoc, ← U.map_comp]
    unfold t r projection
    simp only [toPresheafFiber_presheafFiberDesc, toPresheafFiber_presheafFiberDesc_assoc]
    exact (toPresheafFiber_presheafFiberCompIso_hom_app (Scheme.pointSmallEtale x.val) U _ (liftedGerm f s x V v) F.obj).symm
  have : IsIso (U.map (Pi.lift (f := P) r)) := by
    erw [← isIso_comp_right_iff _ (piComparison U P), ← isIso_comp_left_iff e.hom, w]
    infer_instance
  exact isIso_of_reflects_iso (Pi.lift (f := P) r) U
end GeoVolumeTwo.ETA03

open Opposite IsLocalRing
namespace GeoVolumeTwo.ETA03
set_option maxHeartbeats 400000

section
variable {X Y : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]

/- The equalizer with a section is open and contains the closed point. -/
lemma throughSection (f : Y ⟶ X) [Etale f] (σ : X ⟶ Y) (h : σ ≫ f = 𝟙 X)
    {A : CommRingCat.{u}} [IsLocalRing A] (a : Spec A ⟶ Y)
    (ha : a (closedPoint A) ∈ Set.range σ) : a ≫ f ≫ σ = a := by
  let d := pullback.diagonal f
  let l := pullback.lift (𝟙 Y) (f ≫ σ) (by simp [h] : 𝟙 Y ≫ f = (f ≫ σ) ≫ f)
  have e : σ ≫ l = σ ≫ d := by
    apply pullback.hom_ext <;> simp [l,d]
    rw [← Category.assoc,h,Category.id_comp]
  have hm : (a ≫ l) (closedPoint A) ∈ d.opensRange := by
    obtain ⟨x,hx⟩ := ha
    refine ⟨σ x,?_⟩
    rw [Scheme.Hom.comp_apply, ← hx]
    exact congrArg (fun b : X ⟶ pullback f f => b x) e.symm
  have hr : Set.range (a ≫ l) ⊆ d.opensRange := by
    rintro _ ⟨x,rfl⟩
    change x ∈ (a ≫ l) ⁻¹ᵁ d.opensRange
    rw [Scheme.preimage_eq_top_of_closedPoint_mem _ hm]
    trivial
  have eq : (a ≫ l) ≫ pullback.snd f f = (a ≫ l) ≫ pullback.fst f f := by
    rw [← IsOpenImmersion.lift_fac d (a ≫ l) hr]
    simp only [Category.assoc,d,pullback.diagonal_fst,pullback.diagonal_snd]
  simpa [l] using eq

lemma localSection (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] (f : Y ⟶ Spec (.of R)) [Etale f]
    (p : Point Y K) (hp : f (p (closedPoint K)) = closedPoint R) :
    ∃! σ : Spec (.of R) ⟶ Y, σ ≫ f = 𝟙 _ ∧ p ≫ f ≫ σ = p := by
  let r := Spec.map (CommRingCat.ofHom (residue R))
  obtain ⟨q,hq,hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f r (p (closedPoint K))
    (hp.trans (by rw [Subsingleton.elim (default : Spec (.of (ResidueField R))) (closedPoint _)]
                  exact (comap_closedPoint (residue R)).symm))
  obtain ⟨σ,⟨hs,hr⟩,_⟩ := EtaHensel.etaleSection R f q hq
  have hm : p (closedPoint K) ∈ Set.range σ :=
    ⟨r default, (congrArg (fun a : Spec (.of (ResidueField R)) ⟶ Y => a default) hr).trans hx⟩
  refine ⟨σ, ⟨hs,throughSection f σ hs p hm⟩, ?_⟩
  rintro τ ⟨ht,he⟩
  have ht' : τ (closedPoint R) = p (closedPoint K) := by
    rw [← hp]
    exact congrArg (fun a : Spec (.of K) ⟶ Y => a (closedPoint K)) he
  simpa [← Category.assoc,ht] using (throughSection f σ hs τ (ht'.symm ▸ hm)).symm

open GeoVolumeTwo.Etale.Slice GrothendieckTopology.Point
variable (R : Type u) [CommRing R] [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
  (j : Spec (.of R) ⟶ X) [Etale j] (b : Point (Spec (.of R)) K)
  (hb : b (closedPoint K) = closedPoint R)

abbrev component := MorphismProperty.Over.mk (P := @Etale) ⊤ j (by infer_instance)
abbrev mark : (Scheme.pointSmallEtale (b ≫ j)).fiber.obj (component R j) :=
  Over.homMk b rfl

include hb in
/- A strictly henselian open component with its marked closed point is initial among pointed neighbourhoods. -/
lemma pointedArrow (V : X.Etale) (v : (Scheme.pointSmallEtale (b ≫ j)).fiber.obj V) :
    ∃! a : component R j ⟶ V,
      (Scheme.pointSmallEtale (b ≫ j)).fiber.map a (mark R j b) = v := by
  let p := pullback.lift v.left b (show v.left ≫ V.hom = b ≫ j from Over.w v)
  let q := pullback.snd V.hom j
  have eq : p ≫ q = b := pullback.lift_snd ..
  have hp : q (p (closedPoint K)) = closedPoint R := by
    rw [← Scheme.Hom.comp_apply,eq]; exact hb
  obtain ⟨σ,⟨hs,he⟩,hu⟩ := localSection R q p hp
  have he' : b ≫ σ = p := by rw [← eq, Category.assoc]; exact he
  let a : component R j ⟶ V := MorphismProperty.Over.homMk (σ ≫ pullback.fst V.hom j)
    (by rw [Category.assoc,pullback.condition,← Category.assoc,show σ ≫ pullback.snd V.hom j = _ from hs]; exact Category.id_comp j) trivial
  refine ⟨a, ?_, ?_⟩
  · apply Over.OverMorphism.ext
    change b ≫ σ ≫ pullback.fst V.hom j = v.left
    rw [← Category.assoc,he',pullback.lift_fst]
  · intro t ht
    have ht' : b ≫ t.left = v.left := congrArg Over.Hom.left ht
    let τ := pullback.lift t.left (𝟙 _) (by rw [Category.id_comp]; exact t.w : t.left ≫ V.hom = 𝟙 _ ≫ j)
    have hτ : τ = σ := by
      apply hu
      refine ⟨pullback.lift_snd ..,?_⟩
      rw [← Category.assoc,eq]
      apply pullback.hom_ext <;> simp [τ,p,ht']
    ext
    change t.left = σ ≫ pullback.fst V.hom j
    rw [← hτ,pullback.lift_fst]

include hb in
lemma localFiber (F : AbSheaf X) :
    IsIso ((Scheme.pointSmallEtale (b ≫ j)).toPresheafFiber _ (mark R j b) F.obj) := by
  let Φ := Scheme.pointSmallEtale (b ≫ j)
  let a := fun V v => (pointedArrow R j b hb V v).choose
  have ha (V v) : Φ.fiber.map (a V v) (mark R j b) = v :=
    (pointedArrow R j b hb V v).choose_spec.1
  let r := Φ.presheafFiberDesc (P := F.obj) (fun V v => F.obj.map (a V v).op)
    (by
      intro V W i v
      have h : a V v ≫ i = a W (Φ.fiber.map i v) := by
        apply (pointedArrow R j b hb _ _).choose_spec.2
        rw [Functor.map_comp,ConcreteCategory.comp_apply,ha]
      rw [← F.obj.map_comp,← op_comp,h])
  refine ⟨r,?_,?_⟩
  · have e : a _ (mark R j b) = 𝟙 _ :=
      ((pointedArrow R j b hb _ (mark R j b)).choose_spec.2 _ (by simp)).symm
    simp only [r,Φ, toPresheafFiber_presheafFiberDesc,e,op_id]
    exact F.obj.map_id _
  · apply Φ.presheafFiber_hom_ext
    intro V v
    simp only [r,toPresheafFiber_presheafFiberDesc_assoc]
    exact (Φ.toPresheafFiber_w (a V v) (mark R j b) F.obj).trans (by rw [ha]; exact (Category.comp_id _).symm)

section
variable {I : Type u} (U : X.Etale) (V : I → X.Etale) (p : ∀ i, V i ⟶ U)
    (hc : (⋃ i, Set.range (p i).left) = Set.univ)
    (hm : ∀ i, Mono (p i).left)
    (hd : Pairwise (fun i j => Disjoint (Set.range (p i).left) (Set.range (p j).left)))
    (F : AbSheaf X) (M : AddCommGrpCat.{u})

lemma emptyUnique (Z : X.Etale) (hz : IsEmpty Z.left) (a b : M ⟶ F.obj.obj (op Z)) :
    a = b := by
  let W : Empty → X.Etale := fun _ => Z
  let g : ∀ i, W i ⟶ Z := fun _ => 𝟙 Z
  have h := F.property M _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr (by
    ext x; exact isEmptyElim x))
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,Presieve.isSheafFor_arrows_iff] at h
  exact (h (fun i => isEmptyElim i) (fun i => isEmptyElim i)).unique
    (fun i => isEmptyElim i) (fun i => isEmptyElim i)

include hc hm hd in
/- Test the sheaf condition against an arbitrary group M. Overlaps of distinct components are empty. -/
lemma disjointGlue (t : ∀ i, M ⟶ F.obj.obj (op (V i))) :
    ∃! a : M ⟶ F.obj.obj (op U), ∀ i, a ≫ F.obj.map (p i).op = t i := by
  have h := F.property M _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff p).mpr hc)
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,Presieve.isSheafFor_arrows_iff] at h
  apply h t
  intro i j Z a b e
  by_cases hij : i = j
  · subst j
    have h : a = b := by
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono (p i).left).mp
      exact congrArg (fun k : Z ⟶ U => k.left) e
    rw [h]
  · have hz : IsEmpty Z.left := by
      constructor
      intro z
      have he : a.left ≫ (p i).left = b.left ≫ (p j).left :=
        congrArg (fun k : Z ⟶ U => k.left) e
      exact Set.disjoint_left.mp (hd hij) (Set.mem_range_self (a.left z))
        ⟨b.left z,congrArg (fun k : Z.left ⟶ U.left => k z) he.symm⟩
    exact emptyUnique F M Z hz _ _

include hc hm hd in
lemma disjointIso :
    IsIso (Pi.lift (f := fun i => F.obj.obj (op (V i))) (fun i => F.obj.map (p i).op)) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  constructor
  · intro a b e
    apply (disjointGlue U V p hc hm hd F T (fun i => b ≫ F.obj.map (p i).op)).unique _ (fun _ => rfl)
    intro i
    simpa only [Category.assoc, Pi.lift_comp_π] using
      congrArg (fun k => k ≫ Pi.π (fun j => F.obj.obj (op (V j))) i) e
  · intro b
    obtain ⟨a,ha,_⟩ := disjointGlue U V p hc hm hd F T (fun i => b ≫ Pi.π _ i)
    refine ⟨a,Pi.hom_ext _ _ (fun i => ?_)⟩
    rw [Category.assoc,Pi.lift_comp_π]
    exact ha i
end

abbrev globalGerm (x : Point X K) (F : AbSheaf X) :=
  (Scheme.pointSmallEtale x).toPresheafFiber (identityObject X)
    (Over.homMk x (Category.comp_id _)) F.obj

lemma globalProduct {I : Type u} (D : I → Type u) [∀ i, CommRing (D i)]
    [∀ i, HenselianLocalRing (D i)] [∀ i, IsSepClosed (ResidueField (D i))]
    (a : ∀ i, Spec (.of (D i)) ⟶ X) [∀ i, IsOpenImmersion (a i)]
    (hc : (⋃ i, Set.range (a i)) = Set.univ)
    (hd : Pairwise (fun i j => Disjoint (Set.range (a i)) (Set.range (a j))))
    (v : ∀ i, Point (Spec (.of (D i))) K) (hv : ∀ i, v i (closedPoint K) = closedPoint (D i))
    (F : AbSheaf X) :
    IsIso (Pi.lift (f := fun i => (stalkAb (v i ≫ a i)).obj F)
      (fun i => globalGerm (v i ≫ a i) F)) := by
  let V := fun i => component (D i) (a i)
  let p : ∀ i, V i ⟶ identityObject X := fun i =>
    MorphismProperty.Over.homMk (a i) (Category.comp_id _) trivial
  let P := fun i => F.obj.obj (op (V i))
  let Q := fun i => (stalkAb (v i ≫ a i)).obj F
  let r : ∀ i, P i ⟶ Q i := fun i =>
    (Scheme.pointSmallEtale (v i ≫ a i)).toPresheafFiber _ (mark _ (a i) (v i)) F.obj
  have : ∀ i, IsIso (r i) := fun i => localFiber (D i) (a i) (v i) (hv i) F
  have := disjointIso _ V p hc (fun i => inferInstanceAs (Mono (a i))) hd F
  have w : Pi.lift (f := Q) (fun i => globalGerm (v i ≫ a i) F) =
      Pi.lift (f := P) (fun i => F.obj.map (p i).op) ≫ Limits.Pi.map r := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π, Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc]
    exact ((Scheme.pointSmallEtale (v i ≫ a i)).toPresheafFiber_w (p i)
      (mark _ (a i) (v i)) F.obj).symm
  rw [w]
  infer_instance
end

section
variable {A D K : Type u} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  [CommRing D] [IsLocalRing D] [Field K] [IsAlgClosed K]

/- The residue extension is purely inseparable, so its embedding into the geometric field is unique. -/
lemma localRingLift [Algebra A D] [Module.Finite A D] (e : ResidueField A →+* K) :
    ∃ l : D →+* K, l.comp (algebraMap A D) = e.comp (residue A) ∧
      (∀ t : D →+* K, t.comp (algebraMap A D) = e.comp (residue A) → t = l) ∧
      IsLocalHom l := by
  have := EtaHensel.finiteLocalHom (A := A) (B := D)
  obtain ⟨g,hg⟩ := (IsPurelyInseparable.bijective_comp_algebraMap
    (ResidueField A) (ResidueField D) K).2 e
  change g.comp (algebraMap (ResidueField A) (ResidueField D)) = e at hg
  refine ⟨g.comp (residue D),?_,?_,by infer_instance⟩
  · rw [← hg, RingHom.comp_assoc]
    rfl
  intro t ht
  have hm : RingHom.ker t = maximalIdeal D := by
    apply eq_maximalIdeal
    have := RingHom.ker_isPrime t
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
    have : (RingHom.ker t).under A = maximalIdeal A := by
      ext x
      change (t.comp (algebraMap A D)) x = 0 ↔ _
      rw [ht,RingHom.comp_apply,map_eq_zero_iff e e.injective,residue_eq_zero_iff]
    rw [this]; infer_instance
  let q : ResidueField D →+* K := Ideal.Quotient.lift (maximalIdeal D) t (by rw [← hm]; exact fun _ h => h)
  have hq : q = g := by
    apply IsPurelyInseparable.injective_comp_algebraMap (ResidueField A) (ResidueField D) K
    dsimp only
    rw [hg]
    ext x
    obtain ⟨x,rfl⟩ := residue_surjective x
    exact DFunLike.congr_fun ht x
  rw [← hq]
  rfl

lemma localPoint (f : Spec (.of D) ⟶ Spec (.of A)) [IsFinite f] (e : ResidueField A →+* K) :
    ∃ v : Point (Spec (.of D)) K, v (closedPoint K) = closedPoint D ∧
      ∀ w : Point (Spec (.of D)) K,
      w ≫ f = Spec.map (CommRingCat.ofHom (e.comp (residue A))) ↔ w = v := by
  obtain ⟨r,rfl⟩ := Spec.map_surjective f
  let := r.hom.toAlgebra
  have : Module.Finite A D := (IsFinite.SpecMap_iff r).mp ‹_›
  obtain ⟨l,hl,hu,hi⟩ := localRingLift (D := D) e
  refine ⟨Spec.map (CommRingCat.ofHom l),comap_closedPoint l,?_⟩
  intro w
  obtain ⟨t,rfl⟩ := Spec.map_surjective w
  rw [← Spec.map_comp,Spec.map_injective.eq_iff,Spec.map_injective.eq_iff]
  constructor
  · intro h
    exact CommRingCat.hom_ext (hu t.hom (congrArg CommRingCat.Hom.hom h))
  · rintro rfl
    exact CommRingCat.hom_ext hl
end

structure SplitLocal (X : Scheme.{u}) where
  I : Type u
  D : I → Type u
  [ring : ∀ i, CommRing (D i)]
  [hensel : ∀ i, HenselianLocalRing (D i)]
  [sep : ∀ i, IsSepClosed (ResidueField (D i))]
  iso : (∐ fun i => Spec (.of (D i))) ≅ X
  finite : ∀ i, IsFinite (Sigma.ι _ i ≫ iso.hom)

attribute [instance] SplitLocal.ring SplitLocal.hensel SplitLocal.sep
lemma splitAffine {A B : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] [CommRing B] (f : Spec (.of B) ⟶ Spec (.of A))
    [IsFinite f] : Nonempty (SplitLocal (Spec (.of B))) := by
  obtain ⟨r,rfl⟩ := Spec.map_surjective f
  let := r.hom.toAlgebra
  have : Module.Finite A B := (IsFinite.SpecMap_iff r).mp ‹_›
  obtain ⟨hfin,hbij,h⟩ := EtaHensel.decomposition A B
  let D := fun m : MaximalSpectrum B => Localization.AtPrime m.asIdeal
  let d := fun i => CommRingCat.of (D i)
  let e : CommRingCat.of B ⟶ CommRingCat.of (∀ i, D i) := CommRingCat.ofHom (MaximalSpectrum.toPiLocalization B).toRingHom
  have he : IsIso e := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  let s := asIso (sigmaSpec d) ≪≫ asIso (Spec.map e)
  have : ∀ i, HenselianLocalRing (D i) := fun i => (h i).1
  have : ∀ i, IsSepClosed (ResidueField (D i)) := fun i => (h i).2 inferInstance
  refine ⟨⟨MaximalSpectrum B, D, s, ?_⟩⟩
  intro i
  change IsFinite (Sigma.ι _ i ≫ sigmaSpec d ≫ Spec.map e)
  rw [← Category.assoc,ι_sigmaSpec]
  have : IsFinite (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => D i) i))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ (Function.surjective_eval i))
  infer_instance

lemma splitFinite {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsFinite f] : Nonempty (SplitLocal X) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨d⟩ := splitAffine (B := Γ(X,⊤)) (X.isoSpec.inv ≫ f)
  refine ⟨{ d with iso := d.iso ≪≫ X.isoSpec.symm, finite := ?_ }⟩
  intro i
  change IsFinite (Sigma.ι _ i ≫ d.iso.hom ≫ X.isoSpec.inv)
  rw [← Category.assoc]
  have := d.finite i
  infer_instance

namespace SplitLocal
variable {X : Scheme.{u}} (d : SplitLocal X)
abbrev part (i : d.I) := Sigma.ι (fun i => Spec (.of (d.D i))) i ≫ d.iso.hom

lemma covers : (⋃ i, Set.range (d.part i)) = Set.univ := by
  ext x
  obtain ⟨⟨i,y⟩,hy⟩ := (sigmaMk (fun i => Spec (.of (d.D i)))).surjective (d.iso.inv x)
  rw [sigmaMk_mk] at hy
  refine iff_of_true (Set.mem_iUnion.mpr ⟨i,y,?_⟩) (Set.mem_univ _)
  rw [part,Scheme.Hom.comp_apply,hy,← Scheme.Hom.comp_apply,d.iso.inv_hom_id]
  rfl

lemma disjoint : Pairwise (fun i j => Disjoint (Set.range (d.part i)) (Set.range (d.part j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  have e := d.iso.hom.isOpenEmbedding.injective h
  exact hij (congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp e).symm)
end SplitLocal

lemma isoOfReindex {A : Type (u+1)} [Category.{u} A] [HasLimitsOfSize.{u,u} A]
    {I J : Type u} (e : I ≃ J) (P : J → A) {M : A} (r : ∀ j, M ⟶ P j)
    (h : IsIso (Pi.lift (f := P ∘ e) (fun i => r (e i)))) : IsIso (Pi.lift r) := by
  have w : Pi.lift r ≫ (Pi.reindex e P).inv = Pi.lift (f := P ∘ e) (fun i => r (e i)) := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc,Pi.reindex_inv_π,Pi.lift_comp_π,Pi.lift_comp_π]
  rw [← isIso_comp_right_iff _ (Pi.reindex e P).inv,w]
  exact h

section
variable {A K : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsFinite f] (e : ResidueField A →+* K)
    (F : AbSheaf X)
abbrev closedLift := Spec.map (CommRingCat.ofHom (e.comp (residue A)))

/- Over a strict localization each summand corresponds to exactly one lift of the closed geometric point. -/
lemma strictProduct :
    IsIso (Pi.lift (f := fun x : Lifts f (closedLift e) => (stalkAb x.val).obj F)
      (fun x => globalGerm x.val F)) := by
  obtain ⟨d⟩ := splitFinite f
  have hi (i : d.I) : IsFinite (d.part i) := d.finite i
  choose v hv hw using fun i : d.I => localPoint (D := d.D i) (d.part i ≫ f) e
  let u : d.I → Lifts f (closedLift e) := fun i =>
    ⟨v i ≫ d.part i, by rw [Category.assoc]; exact (hw i _).mpr rfl⟩
  have hb : Function.Bijective u := by
    constructor
    · intro i j h
      by_contra hij
      have eq : (v i ≫ d.part i) (closedPoint K) = (v j ≫ d.part j) (closedPoint K) :=
        congrArg (fun x : Lifts f (closedLift e) => x.val (closedPoint K)) h
      exact Set.disjoint_left.mp (d.disjoint hij)
        (Set.mem_range_self (v i (closedPoint K))) ⟨v j (closedPoint K),eq.symm⟩
    · intro x
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x.val (closedPoint K) ∈ ⋃ i, Set.range (d.part i)
        from d.covers.symm ▸ Set.mem_univ _)
      have hr : Set.range x.val ⊆ (d.part i).opensRange := by
        rintro _ ⟨z,rfl⟩
        rw [Subsingleton.elim z (closedPoint K)]
        exact hi
      let y := IsOpenImmersion.lift (d.part i) x.val hr
      have hy : y ≫ d.part i = x.val := IsOpenImmersion.lift_fac _ _ _
      have he : y = v i := (hw i y).mp (by rw [← Category.assoc,hy]; exact x.property)
      exact ⟨i,Subtype.ext (he ▸ hy : v i ≫ d.part i = x.val)⟩
  apply isoOfReindex (Equiv.ofBijective u hb) (fun x => (stalkAb x.val).obj F)
    (fun x => globalGerm x.val F)
  exact globalProduct d.D d.part d.covers d.disjoint v hv F
end

open Etale.Slice Continuity GrothendieckTopology.Point
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
  (s : Point S K) (f : X ⟶ S) {A : CommRingCat.{u}} (g : Spec A ⟶ S)
  (p : (Functor.const (EtaStrict.N s)).obj (Spec A) ⟶ EtaStrict.diagram s)
  (w : ∀ i, p.app i ≫ EtaStrict.base s i = g)
  (b : Point (Spec A) K) (h : b ≫ g = s)
  (hb : ∀ i, b ≫ p.app i = EtaStrict.liftPoint s i)
  {c : continuousChange.{u}} (a : Adjoints AddCommGrpCat.{u} c) (F : AbSheaf X)

def liftOver : Lifts (pullback.fst g f) b ≃ Lifts f s where
  toFun y := ⟨y.val ≫ pullback.snd g f, by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, y.property,h]⟩
  invFun x := ⟨pullback.lift b x.val (h.trans x.property.symm), by simp⟩
  left_inv y := Subtype.ext (pullback.hom_ext (by simp [y.property]) (by simp))
  right_inv x := Subtype.ext (by simp)

include hb in
lemma graphLift (i : EtaStrict.N s) (y : Lifts (pullback.fst g f) b) :
    (Scheme.pointSmallEtale y.val).fiber.map (ETA01.graph s f g p w i)
      (Over.homMk y.val (Category.comp_id _)) =
    liftedGerm (pullback.snd g f) (y.val ≫ pullback.snd g f) ⟨y.val,rfl⟩ _
      (liftedGerm f s (liftOver s f g b h y) (ETA01.stage s i) i.val) := by
  apply Over.OverMorphism.ext
  change y.val ≫ (ETA01.graph s f g p w i).left = _
  apply pullback.hom_ext
  · simp only [ETA01.graph,Category.assoc,liftedGerm]
    apply pullback.hom_ext <;> simp [liftOver]
    rw [← Category.assoc, y.property]
    exact hb i
  · simp [ETA01.graph,liftedGerm]

abbrev pushF (c : continuousChange.{u}) := (direct AddCommGrpCat.{u} c f).obj F
abbrev pullF := (inverseImage AddCommGrpCat.{u} (pullback.snd g f)).obj F
abbrev comparisonAt (i : EtaStrict.N s) :=
  ((a (pullback.snd g f)).unit.app F).hom.app (op ((change f).obj (ETA01.stage s i))) ≫
    (pullF f g F).obj.map (ETA01.graph s f g p w i).op

include hb in
/- On a pointed affine stage, evaluating the graph restriction agrees with taking a germ and then pulling back. -/
lemma stageEval (i : EtaStrict.N s) (y : Lifts (pullback.fst g f) b) :
    comparisonAt s f g p w (c := c) a F i ≫ globalGerm y.val (pullF f g F) =
      (Scheme.pointSmallEtale s).toPresheafFiber (ETA01.stage s i) i.val (pushF f F c).obj ≫
      projection AddCommGrpCat.{u} c f s (liftOver s f g b h y) F ≫
      unitFiber AddCommGrpCat.{u} (c := c) a (pullback.snd g f) y.val F := by
  unfold comparisonAt globalGerm unitFiber projection
  rw [Category.assoc]
  erw [toPresheafFiber_w,graphLift s f g p w b h hb i y]
  simp only [toPresheafFiber_presheafFiberDesc_assoc]
  erw [toPresheafFiber_naturality_assoc]
  simp only [liftOver,Equiv.coe_fn_mk,toPresheafFiber_presheafFiberDesc]
  try rfl

abbrev stageMap (c : continuousChange.{u}) (i : EtaStrict.N s) :=
  (Scheme.pointSmallEtale s).toPresheafFiber (ETA01.stage s i) i.val (pushF f F c).obj

lemma stageExt [(EtaStrict.inclusion s).Initial] {M : AddCommGrpCat.{u}}
    {l r : (stalkAb s).obj (pushF f F c) ⟶ M}
    (he : ∀ i, stageMap s f F c i ≫ l = stageMap s f F c i ≫ r) : l = r := by
  have hc := (Functor.Final.isColimitWhiskerEquiv (EtaStrict.inclusion s).op _).symm
    ((Scheme.pointSmallEtale s).isColimitPresheafFiberCocone (pushF f F c).obj)
  exact hc.hom_ext (fun i => he i.unop)

def Normalized : Prop :=
  ∃ L : (stalkAb s).obj (pushF f F c) ≅ (pullF f g F).obj.obj (op (identityObject _)),
    ∀ i, stageMap s f F c i ≫ L.hom = comparisonAt s f g p w (c := c) a F i

include h hb in
lemma compareProduct [(EtaStrict.inclusion s).Initial]
    (hn : Normalized s f g p w (c := c) a F)
    (hg : IsIso (Pi.lift (f := fun y : Lifts (pullback.fst g f) b =>
      (stalkAb y.val).obj (pullF f g F)) (fun y => globalGerm y.val (pullF f g F)))) :
    IsIso (Pi.lift (f := fun x : Lifts f s => (stalkAb x.val).obj F)
      (fun x => projection AddCommGrpCat.{u} c f s x F)) := by
  obtain ⟨L,hL⟩ := hn
  let E := liftOver s f g b h
  let P := fun x : Lifts f s => (stalkAb x.val).obj F
  let Q := fun y : Lifts (pullback.fst g f) b => (stalkAb y.val).obj (pullF f g F)
  let r := fun x : Lifts f s => projection AddCommGrpCat.{u} c f s x F
  let u : ∀ y, P (E y) ⟶ Q y := fun y =>
    unitFiber AddCommGrpCat.{u} (c := c) a (pullback.snd g f) y.val F
  have hu : ∀ y, IsIso (u y) := fun y =>
    unitLaw AddCommGrpCat.{u} c a (pullback.snd g f) y.val F
  let t := fun y : Lifts (pullback.fst g f) b => globalGerm y.val (pullF f g F)
  have he : Pi.lift (f := P ∘ E) (fun y => r (E y)) ≫
      Limits.Pi.map (f := P ∘ E) (g := Q) u = L.hom ≫ Pi.lift (f := Q) t := by
    apply Pi.hom_ext
    intro y
    rw [Category.assoc, Pi.map_π, Pi.lift_comp_π_assoc, Category.assoc L.hom,Pi.lift_comp_π]
    symm
    apply stageExt s f F (c := c)
    intro i
    rw [← Category.assoc,hL]
    exact stageEval s f g p w b h hb (c := c) a F i y
  apply isoOfReindex E P r
  rw [← isIso_comp_right_iff _ (Limits.Pi.map (f := P ∘ E) (g := Q) u), he]
  infer_instance
/- Use the degree-zero normalization of cohomological pullback to recover the map on sections. -/
lemma normalize (P : Pull AddCommGrpCat.{u} c)
    (H : ETA01.formula s f c a P 0) (hp : IsLimit (Cone.mk _ p)) :
    Normalized s f g p w (c := c) a F := by
  obtain ⟨e,B,hform⟩ := H
  obtain ⟨k,t,ht⟩ := hform A p hp g w
  let G := pullF f g F
  let Φ := Scheme.pointSmallEtale s
  let L := (relative AddCommGrpCat.{u} f 0).obj F
  let z : L ≅ (pushF f F c).obj :=
    Functor.isoWhiskerLeft (change f).op ((P.zero X).app F)
  let Z := ETA01.zeroIso P G (identityObject _)
  let E := (Φ.presheafFiber.mapIso z).symm ≪≫ (B.app L).symm ≪≫
    (stalkAb s).mapIso (e.app F) ≪≫ t.app F ≪≫ (k.app G).symm ≪≫ Z
  refine ⟨E, fun i => ?_⟩
  let U := ETA01.stage s i
  let V := (change f).obj U
  let q := ETA01.graph s f g p w i
  let α := (a (pullback.snd g f)).unit.app F
  have he := ht F i
  have hd := ETA01.along_zero (d := c) P q α
  change Φ.toPresheafFiber U i.val (pushF f F c).obj ≫
    Φ.presheafFiber.map z.inv ≫ B.inv.app L ≫ (stalkAb s).map (e.hom.app F) ≫
      t.hom.app F ≫ k.inv.app G ≫ Z.hom = _
  dsimp only at he
  erw [toPresheafFiber_naturality_assoc, reassoc_of% he, Iso.hom_inv_id_app_assoc k,hd]
  change (ETA01.zeroIso P F V).inv ≫ (ETA01.zeroIso P F V).hom ≫ _ = _
  exact (ETA01.zeroIso P F V).inv_hom_id_assoc _

theorem abelianFormula : productFormula AddCommGrpCat.{u} := by
  intro d X S f hf K _ _ s F
  obtain ⟨ad,P,h⟩ := ETA01.localization d
  have hform := h f s 0
  obtain ⟨A,hA,r,hr,e,p,⟨hp⟩,w,hb,_,_,_,ha⟩ := EtaStrict.strict s
  rw [ite_eq_left rfl] at ha
  have := ha.2.1
  let g := Spec.map (CommRingCat.ofHom r) ≫ S.fromSpecStalk (s (closedPoint K))
  have := (EtaStrict.indexing s).2.1
  have := (EtaStrict.indexing s).2.2
  have hg : closedLift e ≫ g = s := by
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := EtaStrict.N s)
    rw [show g = p.app i ≫ EtaStrict.base s i from (w i).symm, ← Category.assoc]
    have hx : closedLift e ≫ p.app i = EtaStrict.liftPoint s i := hb i
    rw [hx]
    exact Over.w i.val
  exact compareProduct s f g p w (closedLift e) hg hb (c := d) ad F
    (normalize s f g p w (c := d) ad F P hform hp)
    (strictProduct (pullback.fst g f) e (pullF f g F))

theorem groups : Specs.GeoVolumeTwo.ETA03.groups.{u} :=
  groupsOfFormula abelianFormula

theorem modules : Specs.GeoVolumeTwo.ETA03.modules.{u} :=
  modulesOfFormula (moduleFormula abelianFormula)

end GeoVolumeTwo.ETA03
