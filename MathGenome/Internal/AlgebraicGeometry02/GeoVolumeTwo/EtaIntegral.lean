import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.CategoryTheory.Sites.EpiMono
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLimitAcyclic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Filtered.Connected
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaIntegral

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
noncomputable section
namespace GeoVolumeTwo.EtaIntegral
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} {K : Type u} [Field K]

lemma fieldT1 (f : X ⟶ Spec (.of K)) [IsIntegralHom f] : T1Space X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨r, hr⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  have hi : IsIntegralHom (Spec.map r) := hr.symm ▸ inferInstanceAs (IsIntegralHom (X.isoSpec.inv ≫ f))
  have h : T1Space (PrimeSpectrum Γ(X,⊤)) := by
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap r.hom (IsIntegralHom.SpecMap_iff.mp hi)
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap r.hom x)).mp
      (isClosed_singleton (X := PrimeSpectrum K))
  have : T1Space (Spec Γ(X,⊤)) := h
  exact X.isoSpec.hom.isOpenEmbedding.isEmbedding.t1Space

lemma fieldBasis (f : X ⟶ Spec (.of K)) [IsIntegralHom f] :
    TopologicalSpace.IsTopologicalBasis {U : Set X | IsClopen U} := by
  have := fieldT1 f
  have : IsAffine X := isAffine_of_isAffineHom f
  refine TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset (fun _ h => h.2)
    X.isBasis_affineOpens ?_
  rintro _ ⟨U, hU, rfl⟩
  change IsAffineOpen U at hU
  let V : X.Opens := U
  have : IsAffine V := hU
  have hc : IsClosedMap V.ι := by
    apply (AlgebraicGeometry.isClosedMap_iff_specializingMap V.ι).mpr
    intro x y h
    exact ⟨x, specializes_rfl, Specializes.eq h⟩
  exact ⟨by simpa [V] using hc.isClosed_range, U.2⟩

theorem clopens : Specs.GeoVolumeTwo.EtaIntegral.clopens.{u} := by
  intro X S f hf K _ _ s
  exact fieldBasis (pullback.fst s f)

open Etale.Slice GrothendieckTopology.Point Opposite
variable (A : Type (u+1)) [Category.{u} A] [Abelian A] [HasColimitsOfSize.{u,u} A]
  [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology A]

section
variable [IsAlgClosed K]
abbrev origin (K : Type u) [Field K] [IsAlgClosed K] : Point (Spec (.of K)) K := 𝟙 _

def fieldSections :
    sections A (Spec (.of K)) ≅ (Scheme.pointSmallEtale (origin K)).sheafFiber := by
  let Φ := Scheme.pointSmallEtale (origin K)
  let U := identityObject (Spec (.of K))
  let u : Φ.fiber.obj U := Over.homMk (𝟙 _) (Category.id_comp _)
  let a : ∀ V, Φ.fiber.obj V → (U ⟶ V) := fun V v =>
    MorphismProperty.Over.homMk v.left (Over.w v) trivial
  have ha (V v) : Φ.fiber.map (a V v) u = v := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  refine NatIso.ofComponents (fun F => ⟨Φ.toPresheafFiber U u F.obj,
    Φ.presheafFiberDesc (P := F.obj) (fun V v => F.obj.map (a V v).op) ?_, ?_, ?_⟩)
    (fun {_ _} t => (Φ.toPresheafFiber_naturality t.hom U u).symm)
  · intro V W i v
    rw [← F.obj.map_comp, ← op_comp]
    rfl
  · simp only [toPresheafFiber_presheafFiberDesc]
    exact F.obj.map_id _
  · apply Φ.presheafFiber_hom_ext
    intro V v
    simp only [toPresheafFiber_presheafFiberDesc_assoc]
    exact (Φ.toPresheafFiber_w (a V v) u F.obj).trans (by rw [ha]; exact (Category.comp_id _).symm)

def Comparison (c : continuousChange.{u}) (f : X ⟶ S) : Prop :=
  ∀ (a : Adjoints A c) {W T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ T}
    {g : T ⟶ S} (h : IsPullback p q f g), IsIso (Etale.baseChange (c := c) a h.w)

omit [Abelian A] in
lemma stalkFormula (hA : imageLaws A) (c : continuousChange.{u}) (f : X ⟶ S)
    (hc : Comparison A c f) (s : Point S K) :
    Nonempty (direct A c f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      inverseImage A (pullback.snd s f) ⋙ sections A (pullback s f)) := by
  obtain ⟨a⟩ := hA.1 c
  obtain ⟨e⟩ := (hA.2.1 s).2.2 K (origin K)
  rw [origin, Category.id_comp] at e
  have h := (IsPullback.of_hasPullback s f).flip
  have := hc a h
  exact ⟨Functor.isoWhiskerLeft _ e.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (Etale.baseChange (c := c) a h.w)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (fieldSections A (K := K)).symm ≪≫
      sectionsIso A c _)⟩
end

def Detects : Prop :=
  ∀ (Y : Scheme.{u}) {ι : Type u} (Ω : ι → Type u) [∀ i, Field (Ω i)]
    [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Point Y (Ω i)),
    (⋃ i, Set.range (s i)) = Set.univ →
    JointlyReflectIsomorphisms (fun i => ((Scheme.pointSmallEtale (s i)).sheafFiber : Sh Y A ⥤ A))

lemma detectsAb : Detects AddCommGrpCat.{u} := by
  intro Y ι Ω _ _ s hs
  exact ⟨fun f hf => (EtaStalk.isoAbFamily Y Ω s hs f).mpr hf⟩

lemma detectsMod (R : Type u) [CommRing R] : Detects (ModuleCat.{u} R) := by
  intro Y ι Ω _ _ s hs
  exact ⟨fun f hf => (EtaStalk.isoModFamily Y R Ω s hs f).mpr hf⟩

variable [AB5OfSize.{u,u} A]
lemma unitMono (hA : imageLaws A) (hd : Detects A) (c : continuousChange.{u})
    (f : X ⟶ S) [Surjective f] (a : Adjoints A c) (F : Sh S A) :
    Mono ((a f).unit.app F) := by
  let Ω := fun x : X => AlgebraicClosure (X.residueField x)
  let t : ∀ x, Point X (Ω x) := fun x =>
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (Ω x))) ≫ X.fromSpecResidueField x
  have hc : (⋃ x, Set.range (t x ≫ f)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact Set.mem_iUnion.mpr ⟨x, default, by
      unfold t
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact congrArg f (X.fromSpecResidueField_apply x _)⟩
  have : (inverseImage A f).Faithful := by
    constructor
    intro M N g k h
    apply (hd S Ω (fun x => t x ≫ f) hc).jointlyFaithful.map_injective
    intro x
    obtain ⟨e⟩ := (hA.2.1 f).2.2 _ (t x)
    rw [← cancel_epi (e.hom.app M), ← e.hom.naturality, ← e.hom.naturality,
      Functor.comp_map, Functor.comp_map, h]
  exact (a f).unit_mono_of_L_faithful F

/-- The remaining geometric input for exactness and detection concerns just
schemes integral over algebraically closed fields (no reducedness required). -/
def FibreSections : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) [IsIntegralHom p],
    PreservesFiniteColimits (sections A Y) ∧ (sections A Y).ReflectsIsomorphisms

lemma transferIso {C D : Type*} [Category* C] [Category* D] {L M : C ⥤ D}
    (e : L ≅ M) {U V : C} (t : U ⟶ V) [IsIso (L.map t)] : IsIso (M.map t) := by
  rw [show M.map t = e.inv.app U ≫ L.map t ≫ e.hom.app V by
    rw [← Category.assoc, ← e.inv.naturality, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]]
  infer_instance

omit [Abelian A] [AB5OfSize.{u,u} A] in
lemma reflects (hA : imageLaws A) (hd : Detects A) (hfib : FibreSections A)
    (c : continuousChange.{u}) (f : X ⟶ S) [IsIntegralHom f] (hc : Comparison A c f) :
    (direct A c f).ReflectsIsomorphisms := by
  constructor
  intro F G t ht
  let Ω := fun x : X => AlgebraicClosure (X.residueField x)
  let b : ∀ x, Point X (Ω x) := fun x =>
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (Ω x))) ≫ X.fromSpecResidueField x
  have hb : (⋃ x, Set.range (b x)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, default, by
      unfold b
      rw [Scheme.Hom.comp_apply]
      exact X.fromSpecResidueField_apply x _⟩
  apply ((hd X Ω b hb).isIso_iff t).mpr
  intro x
  let s := b x ≫ f
  let p := pullback.snd s f
  let y : Point (pullback s f) (Ω x) := pullback.lift (𝟙 _) (b x) (Category.id_comp s)
  obtain ⟨e⟩ := stalkFormula A hA c f hc s
  have hi : IsIso ((direct A c f ⋙ (Scheme.pointSmallEtale s).sheafFiber).map t) :=
    (Scheme.pointSmallEtale s).sheafFiber.map_isIso ((direct A c f).map t)
  have hi' : IsIso ((sections A (pullback s f)).map ((inverseImage A p).map t)) :=
    transferIso e t
  have := (hfib (pullback.fst s f)).2
  have := isIso_of_reflects_iso ((inverseImage A p).map t) (sections A (pullback s f))
  obtain ⟨d⟩ := (hA.2.1 p).2.2 _ y
  rw [show y ≫ p = b x from pullback.lift_snd ..] at d
  have : IsIso ((inverseImage A p ⋙ (Scheme.pointSmallEtale y).sheafFiber).map t) :=
    (Scheme.pointSmallEtale y).sheafFiber.map_isIso ((inverseImage A p).map t)
  exact transferIso d t

omit [Abelian A] [AB5OfSize.{u,u} A] in
lemma rightExact [HasLimitsOfSize.{u,u} A] (hA : imageLaws A) (hd : Detects A) (hfib : FibreSections A)
    (c : continuousChange.{u}) (f : X ⟶ S) [IsIntegralHom f] (hc : Comparison A c f) :
    PreservesFiniteColimits (direct A c f) := by
  let Ω := fun x : S => AlgebraicClosure (S.residueField x)
  let b : ∀ x, Point S (Ω x) := fun x =>
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField x) (Ω x))) ≫ S.fromSpecResidueField x
  have hb : (⋃ x, Set.range (b x)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, default, by
      unfold b
      rw [Scheme.Hom.comp_apply]
      exact S.fromSpecResidueField_apply x _⟩
  have h (x : S) : PreservesFiniteColimits (direct A c f ⋙
      (Scheme.pointSmallEtale (b x)).sheafFiber) := by
    obtain ⟨e⟩ := stalkFormula A hA c f hc (b x)
    have := (hfib (pullback.fst (b x) f)).1
    have := (hA.2.1 (pullback.snd (b x) f)).2.1
    exact preservesFiniteColimits_of_natIso e.symm
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {t} ht => ⟨?_⟩⟩⟩⟩
  exact (hd S Ω b hb).jointlyReflectsColimit (fun x =>
    isColimitOfPreserves (direct A c f ⋙ (Scheme.pointSmallEtale (b x)).sheafFiber) ht)

open ZeroObject
lemma detectsZero {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (L : C ⥤ D) [L.PreservesZeroMorphisms] [L.ReflectsIsomorphisms] (F : C)
    (h : IsZero (L.obj F)) : IsZero F := by
  have : IsIso (L.map (0 : F ⟶ 0)) := h.isIso (L.map_isZero (isZero_zero C)) _
  have := isIso_of_reflects_iso (0 : F ⟶ 0) L
  exact (isZero_zero C).of_iso (asIso (0 : F ⟶ 0))

namespace Approximation
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]

abbrev Stage := {D : Subalgebra R B // D.FG}

instance : Nonempty (Stage R B) := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
instance : IsDirectedOrder (Stage R B) where
  directed D E := ⟨⟨D.val ⊔ E.val, D.property.sup E.property⟩,
    show D.val ≤ D.val ⊔ E.val from le_sup_left,
    show E.val ≤ D.val ⊔ E.val from le_sup_right⟩

def rings : Stage R B ⥤ CommRingCat.{u} where
  obj D := .of D.val
  map {D E} i := CommRingCat.ofHom
    (Subalgebra.inclusion (show D.val ≤ E.val from leOfHom i)).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def unionCone : Cocone (rings R B) where
  pt := .of B
  ι := { app := fun D => CommRingCat.ofHom D.val.val.toRingHom
         naturality := by intros; ext; rfl }

def unionColimit : IsColimit (unionCone R B) := by
  have := reflectsColimit_of_reflectsIsomorphisms (rings R B) (forget CommRingCat.{u})
  apply isColimitOfReflects (forget CommRingCat.{u})
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro b
    let D : Stage R B := ⟨Algebra.adjoin R ({b} : Set B),
      Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton b, rfl⟩⟩
    exact ⟨D, (⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩ : D.val), rfl⟩
  · intro D x y h
    have eq : x = y := Subtype.ext h
    subst y
    exact ⟨D, 𝟙 _, rfl⟩

def limitCone := Scheme.Spec.mapCone (unionCone R B).op

def limitProof : IsLimit (limitCone R B) :=
  isLimitOfPreserves Scheme.Spec (unionColimit R B).op

def toBase (D : Stage R B) : Spec ((rings R B).obj D) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R D.val))

lemma factors (D : Stage R B) :
    (limitCone R B).π.app (op D) ≫ toBase R B D =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  change Spec.map ((unionCone R B).ι.app D) ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

lemma finiteStage [Algebra.IsIntegral R B] (D : Stage R B) : IsFinite (toBase R B D) := by
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap R D.val).Finite
  rw [RingHom.finite_algebraMap]
  obtain ⟨s,hs,e⟩ := Subalgebra.fg_def.mp D.property
  rw [← e]
  exact Algebra.finite_adjoin_of_finite_of_isIntegral hs (fun b _ => Algebra.IsIntegral.isIntegral b)

end Approximation

open DerivedCategory.Plus

def IntegralComparison : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegralHom f],
    Comparison A c f

lemma imagesOfComparison [HasLimitsOfSize.{u,u} A]
    [∀ Y : Scheme.{u}, EnoughInjectives (Sh Y A)]
    (hA : imageLaws A) (hd : Detects A) (hfib : FibreSections A)
    (hbc : IntegralComparison A) : Specs.GeoVolumeTwo.EtaIntegral.images A := by
  intro c X S f hf
  have := (EtaImages.adjoints A c f).isRightAdjoint
  have := rightExact A hA hd hfib c f (hbc c f)
  have := reflects A hA hd hfib c f (hbc c f)
  refine ⟨inferInstance, inferInstance, ?_, hbc c f, fun s => stalkFormula A hA c f (hbc c f) s,
    detectsZero (direct A c f), inferInstance, fun hs => unitMono A hA hd c f⟩
  intro n hn F
  let e := Functor.isoWhiskerRight (EtaSlice.singleExact (direct A c f))
    (homologyFunctor (Sh S A) n)
  exact (isZero_homology_of_isLE ((singleFunctor (Sh S A) 0).obj ((direct A c f).obj F))
    0 n (by omega)).of_iso (e.app F)

lemma groupsOfComparison (hfib : FibreSections AddCommGrpCat.{u})
    (hbc : IntegralComparison AddCommGrpCat.{u}) :
    Specs.GeoVolumeTwo.EtaIntegral.groups.{u} :=
  imagesOfComparison _ EtaImages.groups.1 detectsAb hfib hbc

lemma modulesOfComparison
    (hfib : ∀ (R : Type u) [CommRing R], FibreSections (ModuleCat.{u} R))
    (hbc : ∀ (R : Type u) [CommRing R], IntegralComparison (ModuleCat.{u} R)) :
    Specs.GeoVolumeTwo.EtaIntegral.modules.{u} :=
  fun R _ => imagesOfComparison _ (EtaImages.modules R).1 (detectsMod R) (hfib R) (hbc R)


/-- A finite approximation over an affine base, retaining the given source as
cone point, so that inverse images along the projections have the original type. -/
structure FiniteSystem (f : X ⟶ S) where
  I : Type u
  [cat : SmallCategory I]
  [cof : IsCofiltered I]
  D : I ⥤ Scheme.{u}
  affine : ∀ i, IsAffine (D.obj i)
  π : (Functor.const I).obj X ⟶ D
  lim : IsLimit (Cone.mk X π)
  p : D ⟶ (Functor.const I).obj S
  fin : ∀ i, IsFinite (p.app i)
  fac : ∀ i, π.app i ≫ p.app i = f

attribute [instance] FiniteSystem.cat FiniteSystem.cof

open GeoVolumeTwo.EtaIntegral.Approximation in
def finiteSystemOfIso {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.IsIntegral R B] (f : X ⟶ Spec (.of R)) (e : X ≅ Spec (.of B))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = f) : FiniteSystem f := by
  let c := (limitCone R B).extend e.hom
  let hc := IsLimit.extendIso (s := limitCone R B) (X := X) e.hom (limitProof R B)
  refine { I := (Stage R B)ᵒᵖ
           D := (rings R B).op ⋙ Scheme.Spec
           affine := fun i => show IsAffine (Spec ((rings R B).obj i.unop)) from inferInstance
           π := c.π
           lim := hc
           p := { app := fun i => toBase R B i.unop
                  naturality := ?_ }
           fin := fun i => finiteStage R B i.unop
           fac := ?_ }
  · intro i j a
    change Spec.map ((rings R B).map a.unop) ≫ toBase R B j.unop = toBase R B i.unop ≫ 𝟙 _
    unfold toBase
    rw [Category.comp_id, ← Spec.map_comp]
    rfl
  · intro i
    change (e.hom ≫ (limitCone R B).π.app (op i.unop)) ≫ toBase R B i.unop = f
    rw [Category.assoc, factors]
    exact he

open GeoVolumeTwo.EtaIntegral.Approximation in
def finiteSystem {R : Type u} [CommRing R] (f : X ⟶ Spec (.of R))
    [IsIntegralHom f] : FiniteSystem f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let B := Γ(X,⊤)
  let φ : CommRingCat.of R ⟶ B := Spec.homEquiv (X.isoSpec.inv ≫ f)
  have hφ : Spec.map φ = X.isoSpec.inv ≫ f := Spec.homEquiv.symm_apply_apply _
  letI : Algebra R B := φ.hom.toAlgebra
  have hi : Algebra.IsIntegral R B := by
    apply algebraMap_isIntegral_iff.mp
    exact IsIntegralHom.SpecMap_iff.mp (show IsIntegralHom (Spec.map φ) by rw [hφ]; infer_instance)
  exact finiteSystemOfIso (B := B) f X.isoSpec
    (show X.isoSpec.hom ≫ Spec.map φ = f by rw [hφ, Iso.hom_inv_id_assoc])

lemma finiteDiscrete (f : X ⟶ Spec (.of K)) [IsIntegralHom f] (d : FiniteSystem f)
    (i : d.I) : Finite (d.D.obj i).carrier ∧ DiscreteTopology (d.D.obj i) := by
  have := d.fin i
  have : Finite (d.D.obj i).carrier := Set.finite_univ_iff.mp (by
    simpa using (d.p.app i).finite_preimage (Set.finite_univ (α := (Spec (.of K)).carrier)))
  have := fieldT1 (d.p.app i)
  exact ⟨inferInstance, inferInstance⟩

namespace PushSystem
open FiniteSite EtaFiniteSite EtaLimitAcyclic
variable {A : Type (u+1)} [Category.{u} A] {I : Type u} [Category.{u} I]
  {D : I ⥤ Scheme.{u}} (c : Cone D) (d : continuousChange.{u}) (G : Sh c.pt A)

def trans {i j : I} (a : j ⟶ i) :
    (direct A d (c.π.app i)).obj G ⟶
    (direct A d (D.map a)).obj ((direct A d (c.π.app j)).obj G) :=
  (directComp A d _ _ _ (c.w a).symm).inv.app G

lemma trans_cancel {i j : I} (a : j ⟶ i) :
    trans c d G a ≫ EtaFiniteSite.push (𝟙 ((direct A d (c.π.app j)).obj G)) (D.map a) (c.π.app i)
      (c.w a).symm = 𝟙 _ := by
  simp [trans, EtaFiniteSite.push]

def system : FiniteSite.System D A d where
  F i := (direct A d (c.π.app i)).obj G
  tr := trans c d G
  unit i U := by
    have h : trans c d G (𝟙 i) = idLeg d _ (D.map_id i) _ := by
      let e := directComp A d _ _ _ (c.w (𝟙 i)).symm
      apply (cancel_mono (e.hom.app G)).mp
      have t := idLeg_left (d := d) _ (D.map_id i) (𝟙 ((direct A d (c.π.app i)).obj G))
      unfold EtaFiniteSite.push at t
      erw [(direct A d (D.map (𝟙 i))).map_id, Category.id_comp] at t
      exact (e.inv_hom_id_app G).trans t.symm
    rw [h, idLeg_app]
  comp {i j k} a b := by
    change trans c d G (b ≫ a) = trans c d G a ≫ EtaFiniteSite.push (trans c d G b) _ _ (D.map_comp b a)
    let e := directComp A d _ _ _ (c.w (b ≫ a)).symm
    have h := push_comp (trans c d G b) (𝟙 ((direct A d (c.π.app k)).obj G))
      (c.w b).symm (D.map a) (D.map (b ≫ a)) (c.π.app i) (D.map_comp b a) (c.w _).symm
    rw [trans_cancel] at h
    unfold EtaFiniteSite.push at h
    erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h
    apply (cancel_mono (e.hom.app G)).mp
    rw [Category.assoc]
    exact (e.inv_hom_id_app G).trans (by
      unfold EtaFiniteSite.push
      erw [← h]
      exact ((directComp A d _ _ _ (c.w a).symm).inv_hom_id_app G).symm)

def legs : Legs (system c d G) c G := fun _ => 𝟙 _

lemma compatible : Compatible (system c d G) c (legs c d G) := by
  intro i j a
  exact (trans_cancel c d G a).symm

lemma legEpi (Q : Formula D c A) {H : Sh c.pt A}
    (l : Legs (system c d G) c H) (hl : ColimitSheaf (system c d G) c l)
    {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U) :
    Epi (leg (system c d G) c U l (Over.mk (𝟙 i))) := by
  let T := system c d G
  obtain ⟨_,_,h,univ⟩ := (Q d T).2 H l hl i U hu
  constructor
  intro Z f g he
  let m := fun j : Over i => leg T c U l j ≫ f
  obtain ⟨r,hr,uniq⟩ := univ Z m (fun a => by unfold m; rw [← Category.assoc,h])
  refine (uniq f (fun _ => rfl)).trans (uniq g ?_).symm
  intro j
  let a : j ⟶ Over.mk (𝟙 i) := Over.homMk j.hom (Category.comp_id _)
  have : IsIso (step T U a) := by
    unfold step
    have ht : IsIso ((T.tr a.left).hom.app (op ((change (D.map (Over.mk (𝟙 i)).hom)).obj U))) := by
      change IsIso (((directComp A d _ _ _ (c.w a.left).symm).inv.app G).hom.app _)
      infer_instance
    exact IsIso.comp_isIso
  apply (cancel_epi (step T U a)).mp
  unfold m
  rw [← Category.assoc, ← Category.assoc, h]
  exact he.symm

lemma isoAtStage [Balanced A] (Q : Formula D c A) {H : Sh c.pt A}
    (l : Legs (system c d G) c H) (hl : ColimitSheaf (system c d G) c l)
    (f : H ⟶ G) (hf : ∀ i, l i ≫ (direct A d (c.π.app i)).map f = legs c d G i)
    {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U) :
    IsIso (f.hom.app (op ((change (c.π.app i)).obj U))) := by
  let j := Over.mk (𝟙 i)
  let e := (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) _ _ _ (c.w j.hom).symm).hom.app U
  let k := leg (system c d G) c U l j
  have : Epi k := legEpi c d G Q l hl U hu
  have he : k ≫ f.hom.app (op ((change (c.π.app i)).obj U)) = G.obj.map e.op := by
    change ((l j.left).hom.app _ ≫ H.obj.map e.op) ≫ _ = _
    erw [Category.assoc, f.hom.naturality, ← Category.assoc]
    have eq := congrArg (fun t => t.hom.app (op ((change (D.map j.hom)).obj U))) (hf j.left)
    exact (congrArg (fun t => t ≫ G.obj.map e.op) eq).trans (Category.id_comp _)
  have : IsIso (k ≫ f.hom.app (op ((change (c.π.app i)).obj U))) := he.symm ▸ inferInstanceAs (IsIso (G.obj.map e.op))
  have : Mono k := mono_of_mono k (f.hom.app (op ((change (c.π.app i)).obj U)))
  have : IsIso k := isIso_of_mono_of_epi _
  exact IsIso.of_isIso_comp_left k _

variable [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
  [HasLimitsOfSize.{u,u} A] [Balanced A]

lemma isoComparison (hc : IsLimit c) (Q : Formula D c A) {H : Sh c.pt A}
    (l : Legs (system c d G) c H) (hl : ColimitSheaf (system c d G) c l)
    (f : H ⟶ G) (hf : ∀ i, l i ≫ (direct A d (c.π.app i)).map f = legs c d G i) :
    IsIso f := by
  let T := (Scheme.AffineEtale.Spec c.pt).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology c.pt) c.pt.smallEtaleTopology
  have : T.IsEquivalence := EtaBasis.affineComparison c.pt A
  suffices IsIso (T.map f) from isIso_of_reflects_iso f T
  suffices IsIso ((sheafToPresheaf _ _).map (T.map f)) from
    isIso_of_reflects_iso (T.map f) (sheafToPresheaf _ _)
  change IsIso (T.map f).hom
  suffices ∀ W, IsIso ((T.map f).hom.app W) from NatIso.isIso_of_isIso_app _
  intro W
  let U := (Scheme.AffineEtale.Spec c.pt).obj W.unop
  have hu : qcqs _ U := by
    have : IsAffine U.left := by change IsAffine (Spec W.unop.left.unop); infer_instance
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨i,V,hV,⟨e⟩⟩ := descendObject D c hc U hu
  have := isoAtStage c d G Q l hl f hf V hV
  change IsIso (f.hom.app (op U))
  have eq := f.hom.naturality e.inv.op
  have : IsIso (H.obj.map e.inv.op ≫ f.hom.app (op U)) := by rw [eq]; infer_instance
  exact IsIso.of_isIso_comp_left (H.obj.map e.inv.op) _

lemma colimit (hc : IsLimit c) (Q : Formula D c A) :
    ColimitSheaf (system c d G) c (legs c d G) := by
  obtain ⟨H,l,hl⟩ := (Q d (system c d G)).1
  obtain ⟨f,hf,_⟩ := hl.2 G (legs c d G) (compatible c d G)
  have := isoComparison c d G hc Q l hl f hf
  refine ⟨compatible c d G, ?_⟩
  intro Y m hm
  obtain ⟨g,hg,uniq⟩ := hl.2 Y m hm
  refine ⟨inv f ≫ g, ?_, ?_⟩
  · intro i
    rw [← hf, Category.assoc, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id_assoc, hg]
  · intro k hk
    have h : f ≫ k = g := uniq _ (by
      intro i
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hf, hk])
    rw [← h, IsIso.inv_hom_id_assoc]

lemma groups (hc : IsLimit c) (F : AbSheaf c.pt) :
    ColimitSheaf (system c d F) c (legs c d F) :=
  colimit c d F hc (EtaFiniteSite.sections D c hc).1

lemma modules (hc : IsLimit c) {R : Type u} [CommRing R] (F : ModSheaf c.pt R) :
    ColimitSheaf (system c d F) c (legs c d F) :=
  colimit c d F hc ((EtaFiniteSite.sections D c hc).2 R)

end PushSystem

namespace FiniteSystem
variable {f : X ⟶ S} (d : FiniteSystem f) {T W : Scheme.{u}} (g : T ⟶ S)

lemma natural {i j : d.I} (a : i ⟶ j) : d.D.map a ≫ d.p.app j = d.p.app i :=
  (d.p.naturality a).trans (Category.comp_id _)

def overBase : d.I ⥤ Scheme.{u} where
  obj i := pullback (d.p.app i) g
  map {i j} a := pullback.lift (pullback.fst _ _ ≫ d.D.map a) (pullback.snd _ _)
    (by rw [Category.assoc, d.natural, pullback.condition])
  map_id i := by apply pullback.hom_ext <;> simp
  map_comp a b := by apply pullback.hom_ext <;> simp

def toSource : d.overBase g ⟶ d.D where
  app _ := pullback.fst _ _
  naturality _ _ _ := pullback.lift_fst ..

def toTarget : d.overBase g ⟶ (Functor.const d.I).obj T where
  app _ := pullback.snd _ _
  naturality _ _ _ := (pullback.lift_snd ..).trans (Category.comp_id _).symm

lemma finite (i : d.I) : IsFinite ((d.toTarget g).app i) := by
  have := d.fin i
  exact inferInstanceAs (IsFinite (pullback.snd (d.p.app i) g))

lemma square (i : d.I) :
    IsPullback ((d.toSource g).app i) ((d.toTarget g).app i) (d.p.app i) g :=
  .of_hasPullback _ _

variable {g} {p : W ⟶ X} {q : W ⟶ T} (h : IsPullback p q f g)

def baseCone : Cone (d.overBase g) where
  pt := W
  π.app i := pullback.lift (p ≫ d.π.app i) q (by rw [Category.assoc, d.fac, h.w])
  π.naturality i j a := by
    have e : d.π.app i ≫ d.D.map a = d.π.app j := (d.π.naturality a).symm.trans (Category.id_comp _)
    apply pullback.hom_ext <;> simp [overBase,e]

lemma projectionSquare (i : d.I) :
    IsPullback ((d.baseCone h).π.app i) p ((d.toSource g).app i) (d.π.app i) := by
  apply IsPullback.of_right _ (pullback.lift_fst ..) (d.square g i).flip
  change IsPullback (pullback.lift (p ≫ d.π.app i) q _ ≫ pullback.snd _ _) p g (d.π.app i ≫ d.p.app i)
  rw [pullback.lift_snd, d.fac]
  exact h.flip

def baseLimit : IsLimit (d.baseCone h) := by
  have : IsConnected d.I := IsCofiltered.isConnected _
  exact isLimitOfIsPullbackOfIsConnected (d.toSource g) _ (Cone.mk X d.π)
    { hom := p, w := fun i => (d.projectionSquare h i).w.symm } (d.projectionSquare h) d.lim


def cone : Cone d.D := Cone.mk X d.π

lemma transition {i j : d.I} (a : i ⟶ j) : IsAffineHom (d.D.map a) := by
  have := d.affine i
  have := d.affine j
  infer_instance

open FiniteSite in
lemma sheafApproximation (c : continuousChange.{u}) :
    (∀ F : AbSheaf X, ColimitSheaf (PushSystem.system d.cone c F) d.cone
      (PushSystem.legs d.cone c F)) ∧
    (∀ (R : Type u) [CommRing R] (F : ModSheaf X R),
      ColimitSheaf (PushSystem.system d.cone c F) d.cone (PushSystem.legs d.cone c F)) := by
  have := d.affine
  have : ∀ {i j : d.I} (a : i ⟶ j), IsAffineHom (d.D.map a) := fun a => d.transition a
  exact ⟨fun F => PushSystem.groups d.cone c d.lim F,
    fun R _ F => PushSystem.modules d.cone c d.lim F⟩

end FiniteSystem
end GeoVolumeTwo.EtaIntegral

namespace GeoVolumeTwo.EtaIntegral
open GeoVolumeTwo.Etale.Slice GrothendieckTopology.Point Opposite
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/- On a geometric fibre, the étale site admits clopen charts. Disjoint
refinements give lifts across epimorphisms and extension by zero. -/
namespace Fibre
open TopologicalSpace
variable {X : Scheme.{u}}

abbrev obj (U : X.Opens) : X.Etale :=
  MorphismProperty.Over.mk ⊤ U.ι (by infer_instance)

def inclusion (U : X.Opens) : obj U ⟶ identityObject X :=
  MorphismProperty.Over.homMk U.ι (Category.comp_id _) trivial

/-- Every point of an étale object lies in a chart over a clopen of the base. -/
def Charts (X : Scheme.{u}) : Prop :=
  ∀ (Y : X.Etale) (y : Y.left), ∃ (U : X.Opens) (_ : IsClosed (U : Set X))
    (a : obj U ⟶ Y), y ∈ Set.range a.left

lemma refineSieve [CompactSpace X] [ZeroDimensionalSpace X] (h : Charts X)
    (S : Sieve (identityObject X)) (hs : S ∈ X.smallEtaleTopology _) :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (⋃ i, (U i : Set X)) = Set.univ ∧
      Pairwise (fun i j => Disjoint (U i : Set X) (U j : Set X)) ∧
      ∀ i, S (inclusion (U i)) := by
  have localCover (x : X) : ∃ U : X.Opens, x ∈ U ∧ S (inclusion U) := by
    obtain ⟨V,_,hv,le⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp hs
    obtain ⟨i,y,hy⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).mp V.mem₀).1 x
    let Y : X.Etale := MorphismProperty.Over.mk ⊤ _ (hv i)
    let b : Y ⟶ identityObject X := (V.f i).asOverProp X
    have hb : S b := le _ _ ⟨i⟩
    obtain ⟨U,_,a,z,hz⟩ := h Y y
    have eq : a ≫ b = inclusion U := by
      apply MorphismProperty.Over.Hom.ext
      exact (show (a ≫ b).left = U.ι from (Category.comp_id _).symm.trans (a ≫ b).w)
    refine ⟨U,?_, eq ▸ S.downward_closed hb a⟩
    have e : a.left ≫ b.left = U.ι := congrArg (fun t => t.left) eq
    have he : U.ι z = x := by rw [← e, Scheme.Hom.comp_apply]; exact (congrArg b.left hz).trans hy
    exact he ▸ z.property
  choose V hv hm using localCover
  have hc : IsOpenCover (fun x => (V x : Opens X)) := by
    apply IsOpenCover.of_sets (fun x => (V x).isOpen)
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hv x⟩
  obtain ⟨n,W,hw,hu,hd⟩ := hc.exists_finite_nonempty_disjoint_clopen_cover
  let U : Fin n → X.Opens := fun i => ⟨W i, (W i).isOpen⟩
  refine ⟨n,U,Set.eq_univ_of_univ_subset hu,fun i j hij => Clopens.coe_disjoint.mpr (hd hij),?_⟩
  intro i
  obtain ⟨x,hx⟩ := (hw i).2
  have e : U i ≤ V x := hx
  let a : obj (U i) ⟶ obj (V x) := MorphismProperty.Over.homMk (X.homOfLE e) (X.homOfLE_ι e) trivial
  have eq : a ≫ inclusion (V x) = inclusion (U i) :=
    MorphismProperty.Over.Hom.ext (X.homOfLE_ι e)
  exact eq ▸ S.downward_closed (hm x) a

variable {B : Type (u+1)} [Category.{u} B] {M : B}

lemma joint {Y : X.Etale} {I : Type*} {Z : I → X.Etale} (a : ∀ i, Z i ⟶ Y)
    (ha : (⋃ i, Set.range (a i).left) = Set.univ)
    (F : Sh X B) {s t : M ⟶ F.obj.obj (op Y)}
    (he : ∀ i, s ≫ F.obj.map (a i).op = t ≫ F.obj.map (a i).op) : s = t := by
  have h := F.property M _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff a).mpr ha)
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,Presieve.isSheafFor_arrows_iff] at h
  apply (h (fun i => t ≫ F.obj.map (a i).op) ?_).unique he (fun _ => rfl)
  intro i j T f g eq
  change (_ ≫ _) ≫ F.obj.map f.op = (_ ≫ _) ≫ F.obj.map g.op
  rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp, eq]

lemma glue {I : Type*} (U : I → X.Opens)
    (hu : (⋃ i, (U i : Set X)) = Set.univ)
    (hd : Pairwise (fun i j => Disjoint (U i : Set X) (U j : Set X)))
    (F : Sh X B) (s : ∀ i, M ⟶ F.obj.obj (op (obj (U i)))) :
    ∃! t : M ⟶ F.obj.obj (op (identityObject X)),
      ∀ i, t ≫ F.obj.map (inclusion (U i)).op = s i := by
  have h := F.property M _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff
    (fun i => inclusion (U i))).mpr (by simpa [inclusion] using hu))
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,Presieve.isSheafFor_arrows_iff] at h
  apply h s
  intro i j T f g eq
  by_cases hij : i = j
  · subst j
    have e : f = g := MorphismProperty.Over.Hom.ext
      ((cancel_mono (U i).ι).mp (f.w.trans g.w.symm))
    rw [e]
  · have hh : IsEmpty T.left := by
      constructor
      intro x
      refine (Set.disjoint_left.mp (hd hij)) (a := T.hom x) ?_ ?_
      · rw [← (show f.left ≫ (U i).ι = T.hom from f.w), Scheme.Hom.comp_apply]
        exact (f.left x).property
      · rw [← (show g.left ≫ (U j).ι = T.hom from g.w), Scheme.Hom.comp_apply]
        exact (g.left x).property
    exact joint (I := PEmpty.{u+1}) (Z := fun _ => T) (fun _ => 𝟙 T)
      (by ext x; exact isEmptyElim x) F (fun i => i.elim)

def extension [HasZeroMorphisms B] (U : X.Opens) (hu : IsClosed (U : Set X))
    (F : Sh X B) : SplitEpi (F.obj.map (inclusion U).op) := by
  let V : X.Opens := ⟨_,hu.isOpen_compl⟩
  let W : Fin 2 → X.Opens := ![U,V]
  have hw : (⋃ i, (W i : Set X)) = Set.univ := by
    ext x
    simp [Fin.exists_fin_two, W,V, Classical.em]
  have hd : Pairwise (fun i j => Disjoint (W i : Set X) (W j : Set X)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [W,V,Set.disjoint_left]
  let s : ∀ i, F.obj.obj (op (obj U)) ⟶ F.obj.obj (op (obj (W i))) :=
    fun i => if h : i = 0 then h.symm ▸ (𝟙 (F.obj.obj (op (obj (W 0))))) else 0
  exact ⟨(glue W hw hd F s).choose, (glue W hw hd F s).choose_spec.1 0⟩

lemma faithful [HasZeroMorphisms B] (h : Charts X) :
    (sections B X).Faithful := by
  constructor
  intro F G f g eq
  change f.hom.app (op (identityObject X)) = g.hom.app (op (identityObject X)) at eq
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Y
  choose U hc a ha using h Y.unop
  apply joint a (by exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨y,ha y⟩) G
  intro y
  erw [← f.hom.naturality, ← g.hom.naturality]
  have : IsSplitEpi (F.obj.map (inclusion (U y)).op) := ⟨⟨extension _ (hc y) F⟩⟩
  apply congrArg (F.obj.map (a y).op ≫ ·)
  apply (cancel_epi (F.obj.map (inclusion (U y)).op)).mp
  erw [f.hom.naturality, g.hom.naturality,eq]

section
variable {FB : B → B → Type u} {CB : B → Type u}
  [∀ X Y, FunLike (FB X Y) (CB X) (CB Y)] [ConcreteCategory.{u} B FB]
  [(forget B).IsCorepresentable]

lemma globalLift [CompactSpace X] [ZeroDimensionalSpace X] (h : Charts X)
    {F G : Sh X B} (f : F ⟶ G) [Sheaf.IsLocallySurjective f] :
    Epi ((sections B X).map f) := by
  let E := (forget B).corepresentableBy
  have surj : Function.Surjective ((forget B).map ((sections B X).map f)) := by
    intro s
    obtain ⟨n,U,hu,hd,hs⟩ := refineSieve h _
      (Presheaf.imageSieve_mem X.smallEtaleTopology f.hom (U := op (identityObject X)) s)
    let y := fun i => Presheaf.localPreimage f.hom s (inclusion (U i)) (hs i)
    let t := fun i => E.homEquiv.symm (y i)
    obtain ⟨r,hr,_⟩ := glue U hu hd F t
    refine ⟨E.homEquiv r,?_⟩
    change (forget B).map (f.hom.app (op (identityObject X))) (E.homEquiv r) = s
    rw [← E.homEquiv_comp, ← Equiv.eq_symm_apply]
    apply joint (fun i => inclusion (U i)) (by simpa [inclusion] using hu) G
    intro i
    rw [Category.assoc, ← f.hom.naturality, ← Category.assoc, hr]
    apply E.homEquiv.injective
    rw [E.homEquiv_comp,E.homEquiv_comp, Equiv.apply_symm_apply]
    unfold t
    rw [Equiv.apply_symm_apply]
    exact (hs i).choose_spec
  exact (forget B).epi_of_epi_map ((epi_iff_surjective _).mpr surj)
end

lemma consequences [Abelian B] [HasSheafify X.smallEtaleTopology B]
    (h : Charts X) (he : ∀ {F G : Sh X B} (f : F ⟶ G) [Epi f],
      Epi ((sections B X).map f)) :
    PreservesFiniteColimits (sections B X) ∧ (sections B X).ReflectsIsomorphisms := by
  have := faithful (B := B) h
  constructor
  · apply (CategoryTheory.Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
    intro S hs
    have := hs.epi_g
    exact ⟨((CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
      (sections B X)).mp inferInstance S hs).1, he S.g⟩
  · constructor
    intro F G f hf
    have := (sections B X).mono_of_mono_map (f := f) inferInstance
    have := (sections B X).epi_of_epi_map (f := f) inferInstance
    exact isIso_of_mono_of_epi _

lemma abelian [CompactSpace X] [ZeroDimensionalSpace X] (h : Charts X) :
    PreservesFiniteColimits (sections AddCommGrpCat.{u} X) ∧
      (sections AddCommGrpCat.{u} X).ReflectsIsomorphisms := by
  apply consequences h
  intro F G f hf
  have := (Sheaf.isLocallySurjective_iff_epi' _ f).mpr hf
  exact globalLift h f

lemma modules [CompactSpace X] [ZeroDimensionalSpace X] (h : Charts X) (R : Type u) [CommRing R]
    [(forget (ModuleCat.{u} R)).IsCorepresentable] :
    PreservesFiniteColimits (sections (ModuleCat.{u} R) X) ∧
      (sections (ModuleCat.{u} R) X).ReflectsIsomorphisms := by
  apply consequences h
  intro F G f hf
  have := (Sheaf.isLocallySurjective_iff_epi' _ f).mpr hf
  exact globalLift h f

variable {Y Z : Scheme.{u}}
def ChartAt (f : Y ⟶ X) (y : Y) : Prop :=
  ∃ (T : Scheme.{u}) (r : T ⟶ Y), y ∈ Set.range r ∧ IsOpenImmersion (r ≫ f)

lemma changeChart (f : Y ⟶ X) (g : Z ⟶ X) (z : (pullback f g).carrier)
    (h : ChartAt f (pullback.fst f g z)) : ChartAt (pullback.snd f g) z := by
  obtain ⟨T,r,⟨y,hy⟩,hr⟩ := h
  obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := r)
    (g := pullback.fst f g) y z hy
  refine ⟨_,pullback.snd r (pullback.fst f g),⟨w,hw⟩,?_⟩
  let sq := (IsPullback.of_hasPullback r (pullback.fst f g)).paste_vert
    (IsPullback.of_hasPullback f g)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq hr

lemma transferChart {f : Y ⟶ X} {g : Z ⟶ X} (a : Y ⟶ Z) (e : a ≫ g = f)
    (y : Y) (hy : ChartAt f y) : ChartAt g (a y) := by
  obtain ⟨T,r,⟨x,rfl⟩,hr⟩ := hy
  exact ⟨T,r ≫ a,⟨x,rfl⟩,by rw [Category.assoc,e]; exact hr⟩

lemma chartsOfLocal [ZeroDimensionalSpace X]
    (h : ∀ (Y : X.Etale) [IsAffine Y.left] (y : Y.left), ChartAt Y.hom y) : Charts X := by
  intro Y y
  obtain ⟨_, ⟨V, hV, rfl⟩, hy, _⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ y) isOpen_univ
  let W : Y.left.Opens := V
  have : IsAffine W := hV
  let B : X.Etale := MorphismProperty.Over.mk ⊤ (W.ι ≫ Y.hom) (by infer_instance)
  have : IsAffine B.left := inferInstanceAs (IsAffine W)
  have h' : ChartAt Y.hom y := transferChart (f := B.hom) W.ι rfl ⟨y,hy⟩ (h B ⟨y,hy⟩)
  obtain ⟨T,r,⟨z,rfl⟩,hr⟩ := h'
  let b : T ⟶ X := r ≫ Y.hom
  obtain ⟨U,hU,hz,hu⟩ := exists_isClopen_mem_of_isOpen b.opensRange.isOpen
    (show b z ∈ b.opensRange from Set.mem_range_self z)
  let O : X.Opens := ⟨U,hU.isOpen⟩
  have hs : Set.range O.ι ⊆ b.opensRange := by rw [Scheme.Opens.range_ι]; exact hu
  let k := IsOpenImmersion.lift b O.ι hs
  have hk : k ≫ b = O.ι := IsOpenImmersion.lift_fac _ _ _
  let a : obj O ⟶ Y := MorphismProperty.Over.homMk (k ≫ r) (by rw [Category.assoc]; exact hk) trivial
  let u : (O : Scheme) := ⟨b z,hz⟩
  have hu' : k u = z := b.isOpenEmbedding.injective
    (congrArg (fun t : (O : Scheme) ⟶ X => t u) hk)
  exact ⟨O,hU.isClosed,a,u,congrArg r hu'⟩

def FiniteCharts : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [IsFinite f] (Y : X.Etale) (y : Y.left), ChartAt Y.hom y

lemma ofFiniteCharts (hc : FiniteCharts.{u}) {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Spec (.of K)) [IsIntegralHom f] : Charts X := by
  have : ZeroDimensionalSpace X :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr (fieldBasis f)
  apply chartsOfLocal
  intro Y hY y
  let d := finiteSystem f
  have := d.affine
  have : ∀ {i j : d.I} (a : i ⟶ j), IsAffineHom (d.D.map a) := fun a => d.transition a
  have hy : qcqs X Y := ⟨inferInstance, inferInstance⟩
  obtain ⟨i,V,_,⟨e⟩⟩ := EtaFiniteSite.descendObject d.D d.cone d.lim Y hy
  have := d.fin i
  let z := e.inv.left y
  have hz : ChartAt ((change (d.π.app i)).obj V).hom z :=
    changeChart V.hom (d.π.app i) z (hc (d.p.app i) V _)
  have eq : e.hom.left z = y :=
    congrArg (fun a : Y ⟶ Y => a.left y) e.inv_hom_id
  exact eq ▸ transferChart e.hom.left (MorphismProperty.Over.w e.hom) z hz

lemma abelianFibres (hc : FiniteCharts.{u}) : FibreSections AddCommGrpCat.{u} := by
  intro K _ _ X f hf
  have : IsAffine X := isAffine_of_isAffineHom f
  have : ZeroDimensionalSpace X :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr (fieldBasis f)
  exact abelian (ofFiniteCharts hc f)

lemma moduleFibres (hc : FiniteCharts.{u}) (R : Type u) [CommRing R] :
    FibreSections (ModuleCat.{u} R) := by
  intro K _ _ X f hf
  have : IsAffine X := isAffine_of_isAffineHom f
  have : ZeroDimensionalSpace X :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr (fieldBasis f)
  have := EtaFiniteSite.moduleCorepresentable R
  exact modules (ofFiniteCharts hc f) R

open IsLocalRing
lemma localChart (hs : Specs.GeoVolumeTwo.EtaHensel.etaleSection.{u})
    [T1Space X] {D : Type u} [CommRing D] [HenselianLocalRing D]
    [IsSepClosed (ResidueField D)]
    (p : Spec (.of D) ⟶ X) [IsOpenImmersion p] (Y : X.Etale)
    (y : Y.left) (hy : Y.hom y ∈ Set.range p) : ChartAt Y.hom y := by
  let r := Spec.map (CommRingCat.ofHom (residue D))
  obtain ⟨z,hz⟩ := hy
  have hp : p z = p (closedPoint D) :=
    (Specializes.map (specializes_closedPoint (R := D) z) p.continuous).eq
  have he : Y.hom y = (r ≫ p) default := by
    rw [Scheme.Hom.comp_apply]
    rw [Subsingleton.elim (default : Spec (.of (ResidueField D))) (closedPoint _)]
    exact hz.symm.trans (hp.trans (congrArg p (comap_closedPoint (residue D)).symm))
  obtain ⟨v,hv,hy'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed Y.hom (r ≫ p) y he
  let a := pullback.lift v r hv
  obtain ⟨s,⟨e,w⟩,_⟩ := hs D (pullback.snd Y.hom p) a (pullback.lift_snd ..)
  refine ⟨_,s ≫ pullback.fst Y.hom p,⟨r default,?_⟩,?_⟩
  · have he' : r ≫ s ≫ pullback.fst Y.hom p = v := by
      rw [← Category.assoc,show r ≫ s = a from w,pullback.lift_fst]
    exact (congrArg (fun t : Spec (.of (ResidueField D)) ⟶ Y.left => t default) he').trans hy'
  · rw [Category.assoc, pullback.condition, ← Category.assoc, e, Category.id_comp]
    infer_instance

lemma sepResidue (K : Type u) [Field K] [IsAlgClosed K] :
    IsSepClosed (ResidueField K) := by
  have := IsAlgClosed.of_ringEquiv K (ResidueField K)
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩)
  infer_instance

theorem finiteCharts : FiniteCharts.{u} := by
  intro K _ _ X f hf Y y
  have := sepResidue K
  have := fieldT1 f
  obtain ⟨d⟩ := ETA03.splitFinite f
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp
    (d.covers.symm ▸ Set.mem_univ (Y.hom y) : Y.hom y ∈ ⋃ i, Set.range (d.part i))
  exact localChart EtaHensel.etaleSection (d.part i) Y y hi

theorem groups : FibreSections AddCommGrpCat.{u} := abelianFibres finiteCharts
theorem modulesAll (R : Type u) [CommRing R] : FibreSections (ModuleCat.{u} R) :=
  moduleFibres finiteCharts R
end Fibre

/- Pull a system and its colimit along a map of inverse diagrams.
The unit identity below identifies the transitions with the actual mates. -/
namespace Transport
open FiniteSite EtaLimitAcyclic
variable {B : Type (u+1)} [Category.{u} B] {c : continuousChange.{u}}
  {W X Y Z : Scheme.{u}}

def join {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    {F : Sh X B} {G : Sh Y B} {H : Sh Z B}
    (x : H ⟶ (direct B c q).obj G) (y : G ⟶ (direct B c p).obj F)
    (e : r = p ≫ q) : H ⟶ (direct B c r).obj F :=
  x ≫ EtaFiniteSite.push y q r e

lemma assoc {p : W ⟶ X} {q : X ⟶ Y} {r : Y ⟶ Z}
    {s : W ⟶ Y} {t : X ⟶ Z} {u : W ⟶ Z}
    {F : Sh W B} {G : Sh X B} {H : Sh Y B} {L : Sh Z B}
    (x : L ⟶ (direct B c r).obj H) (y : H ⟶ (direct B c q).obj G)
    (z : G ⟶ (direct B c p).obj F)
    (et : t = q ≫ r) (eu : u = p ≫ t) (es : s = p ≫ q) :
    join (join x y et) z eu =
      join x (join y z es) (show u = s ≫ r by rw [eu,et,es,Category.assoc]) := by
  unfold join
  rw [Category.assoc, EtaFiniteSite.push_comp y z es r t u et eu]

lemma post {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    {F F' : Sh X B} {G : Sh Y B} {H : Sh Z B}
    (x : H ⟶ (direct B c q).obj G) (y : G ⟶ (direct B c p).obj F)
    (e : r = p ≫ q) (t : F ⟶ F') :
    join x y e ≫ (direct B c r).map t = join x (y ≫ (direct B c p).map t) e := by
  unfold join EtaFiniteSite.push
  rw [Category.assoc, Category.assoc, ← NatTrans.naturality, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rfl

variable [HasColimitsOfSize.{u,u} B] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B]
  (a : Adjoints B c)

def pull {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) {F : Sh X B} {G : Sh Z B} (x : G ⟶ (direct B c f).obj F) :
    (inverseImage B g).obj G ⟶ (direct B c q).obj ((inverseImage B p).obj F) :=
  (inverseImage B g).map x ≫ (Etale.baseChange (c := c) a w).app F

lemma unitPull {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ f = q ≫ g) {F : Sh X B} {G : Sh Z B} (x : G ⟶ (direct B c f).obj F)
    {r : W ⟶ Z} (e : r = q ≫ g) :
    join ((a g).unit.app G) (pull a w x) e =
      join x ((a p).unit.app F) (e.trans w.symm) := by
  have er := e.trans w.symm
  revert e
  subst r
  intro e
  let l := directComp B c p f _ rfl
  let k := directComp B c q g _ w
  have h := unit_mateEquiv_symm (a p) (a g) (l.hom ≫ k.inv) F
  have nat : x ≫ (a g).unit.app _ =
      (a g).unit.app G ≫ (direct B c g).map ((inverseImage B g).map x) :=
    (a g).unit.naturality x
  unfold join EtaFiniteSite.push pull
  rw [CategoryTheory.Functor.map_comp, Category.assoc, ← Category.assoc, ← nat, Category.assoc]
  congr 1
  rw [← Category.assoc]
  change (_ ≫ (direct B c g).map _) ≫ k.hom.app _ = _ ≫ l.hom.app _
  exact (congrArg (· ≫ k.hom.app _) h.symm).trans (by
    erw [NatTrans.comp_app, Category.assoc, Category.assoc, k.inv_hom_id_app, Category.comp_id])

lemma cancelUnit {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    {F : Sh X B} {G : Sh Z B} (e : r = p ≫ q)
    (x y : (inverseImage B q).obj G ⟶ (direct B c p).obj F)
    (h : join ((a q).unit.app G) x e = join ((a q).unit.app G) y e) :
    x = y := by
  apply ((a q).homEquiv _ _).injective
  apply (cancel_mono ((directComp B c p q r e).hom.app F)).mp
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc, Category.assoc]
  exact h

lemma liftJoin {T : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {k : T ⟶ W} {s : T ⟶ X} {t : T ⟶ Y} {r : T ⟶ Z}
    (w : p ≫ f = q ≫ g) {F : Sh X B} {G : Sh Z B} {H : Sh T B}
    (x : G ⟶ (direct B c f).obj F)
    (y : (inverseImage B p).obj F ⟶ (direct B c k).obj H)
    (et : t = k ≫ q) (es : s = k ≫ p) (er : r = t ≫ g) :
    join ((a g).unit.app G) (join (pull a w x) y et) er =
      join x (join ((a p).unit.app F) y es) (show r = s ≫ f by
        rw [er,es,et,Category.assoc,Category.assoc,w]) := by
  have ek : r = k ≫ p ≫ f := by rw [er,et,Category.assoc,w]
  rw [← assoc _ _ _ w ek, unitPull, assoc _ _ _ _ _ es]

lemma pullJoin {T V : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {k : T ⟶ W} {l : V ⟶ X} {m : T ⟶ V} {t : T ⟶ Y} {r : V ⟶ Z}
    (w : p ≫ f = q ≫ g) (v : m ≫ l = k ≫ p)
    {F : Sh X B} {G : Sh Z B} {H : Sh V B}
    (x : G ⟶ (direct B c f).obj F) (y : F ⟶ (direct B c l).obj H)
    (et : t = k ≫ q) (er : r = l ≫ f) :
    pull a (show m ≫ r = t ≫ g by rw [er,et,← Category.assoc,v,Category.assoc,w,Category.assoc])
      (join x y er) = join (pull a w x) (pull a v y) et := by
  apply cancelUnit a (show m ≫ r = t ≫ g by rw [er,et,← Category.assoc,v,Category.assoc,w,Category.assoc])
  rw [unitPull, liftJoin a w x _ et v, unitPull, assoc _ _ _ er _ rfl]

omit [HasColimitsOfSize.{u,u} B] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B] in
lemma joinId {p : X ⟶ Y} {q : X ⟶ X} (hq : q = 𝟙 X)
    {F : Sh X B} {G : Sh Y B} (x : G ⟶ (direct B c p).obj F) :
    join x (idLeg c q hq F) (show p = q ≫ p by rw [hq,Category.id_comp]) = x := by
  subst q
  have e := NatTrans.congr_app (EtaImages.directUnits B c p).1 F
  simp only [NatTrans.comp_app, CategoryTheory.Functor.leftUnitor_inv_app,
    CategoryTheory.Functor.whiskerRight_app, Category.id_comp] at e
  unfold join EtaFiniteSite.push idLeg
  rw [← e, Iso.inv_hom_id_app, Category.comp_id]

lemma pullId {p : X ⟶ Y} {q : X ⟶ X} {r : Y ⟶ Y} (hq : q = 𝟙 X) (hr : r = 𝟙 Y)
    (F : Sh Y B) :
    pull a (show p ≫ r = q ≫ p by rw [hr,hq,Category.comp_id,Category.id_comp])
      (idLeg c r hr F) = idLeg c q hq ((inverseImage B p).obj F) := by
  apply cancelUnit a (show p = q ≫ p by rw [hq,Category.id_comp])
  rw [unitPull, joinId]
  exact idLeg_left _ hr _

variable {I : Type u} [Category.{u} I] {D E : I ⥤ Scheme.{u}}
  (p : E ⟶ D) (S : FiniteSite.System D B c)

def system : FiniteSite.System E B c where
  F i := (inverseImage B (p.app i)).obj (S.F i)
  tr a' := pull a (p.naturality a').symm (S.tr a')
  unit i U := by
    have he : S.tr (𝟙 i) = idLeg c _ (D.map_id i) (S.F i) := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      exact (S.unit i V.unop).trans (idLeg_app _ _ _ _).symm
    rw [he, pullId a (E.map_id i) (D.map_id i), idLeg_app]
  comp {i j k} x y := by
    rw [S.comp]
    exact pullJoin a (p.naturality x).symm (p.naturality y).symm
      (S.tr x) (S.tr y) (E.map_comp ..) (D.map_comp ..)

variable {s : Cone D} {t : Cone E} {b : t.pt ⟶ s.pt}
  (w : ∀ i, b ≫ s.π.app i = t.π.app i ≫ p.app i) {F : Sh s.pt B} (l : Legs S s F)

def legs : Legs (system a p S) t ((inverseImage B b).obj F) :=
  fun i => pull a (w i) (l i)

lemma compatible (hl : Compatible S s l) : Compatible (system a p S) t (legs a p S w l) := by
  intro i j x
  change pull a (w i) (l i) = _
  rw [hl x]
  exact pullJoin a (p.naturality x).symm (w j) (S.tr x) (l j) (t.w x).symm (s.w x).symm

variable {H : Sh t.pt B} (m : Legs (system a p S) t H)
include w in
def transpose : Legs S s ((direct B c b).obj H) :=
  fun i => join ((a (p.app i)).unit.app (S.F i)) (m i) (w i) ≫
    (directComp B c b (s.π.app i) _ rfl).inv.app H

lemma transpose_eq (i : I) {r : t.pt ⟶ D.obj i} (e : r = b ≫ s.π.app i) :
    join ((a (p.app i)).unit.app (S.F i)) (m i) (e.trans (w i)) =
    transpose a p S w m i ≫ (directComp B c b (s.π.app i) r e).hom.app H := by
  subst r
  unfold transpose
  erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

lemma down (hm : Compatible (system a p S) t m) :
    Compatible S s (transpose a p S w m) := by
  intro i j x
  let e := directComp B c b (s.π.app i) _ rfl
  apply (cancel_mono (e.hom.app H)).mp
  change _ ≫ (directComp B c b (s.π.app i) _ rfl).hom.app H =
    join (S.tr x) (transpose a p S w m j) (s.w x).symm ≫ _
  rw [← transpose_eq]
  have ht : m i = join (pull a (p.naturality x).symm (S.tr x)) (m j) (t.w x).symm := hm x
  rw [ht, liftJoin a (p.naturality x).symm _ _ _ (w j), transpose_eq a p S w m j rfl]
  unfold join EtaFiniteSite.push
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [EtaImages.compApp B c b (s.π.app j) (D.map x) H _ (s.π.app i) _ rfl (s.w x).symm rfl]

lemma facEquiv (u : (inverseImage B b).obj F ⟶ H) (i : I) :
    legs a p S w l i ≫ (direct B c (t.π.app i)).map u = m i ↔
    l i ≫ (direct B c (s.π.app i)).map ((a b).homEquiv F H u) = transpose a p S w m i := by
  have eq : join ((a (p.app i)).unit.app (S.F i))
      (legs a p S w l i ≫ (direct B c (t.π.app i)).map u) (w i) =
      (l i ≫ (direct B c (s.π.app i)).map ((a b).homEquiv F H u)) ≫
        (directComp B c b (s.π.app i) _ rfl).hom.app H := by
    unfold legs
    rw [← post, unitPull, post, Adjunction.homEquiv_unit]
    exact (Category.assoc ..).symm
  constructor
  · intro h
    apply (cancel_mono ((directComp B c b (s.π.app i) _ rfl).hom.app H)).mp
    rw [← eq,h]
    exact transpose_eq a p S w m i rfl
  · intro h
    apply cancelUnit a (w i)
    rw [eq,h]
    exact (transpose_eq a p S w m i rfl).symm

lemma colimit (hl : ColimitSheaf S s l) :
    ColimitSheaf (system a p S) t (legs a p S w l) := by
  refine ⟨compatible a p S w l hl.1, ?_⟩
  intro H m hm
  obtain ⟨v,hv,huniq⟩ := hl.2 _ _ (down a p S w m hm)
  refine ⟨((a b).homEquiv F H).symm v, fun i => (facEquiv a p S w l m _ i).mpr ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact hv i
  · intro u hu
    exact (Equiv.eq_symm_apply _).mpr (huniq _ (fun i => (facEquiv a p S w l m u i).mp (hu i)))

end Transport

namespace StageSections
open FiniteSite
variable {B : Type (u+1)} [Category.{u} B] {c : continuousChange.{u}}
  {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} {s : Cone D}
  {S : FiniteSite.System D B c} {F : Sh s.pt B} {l : Legs S s F}

lemma legIso (Q : Formula D s B) (hl : ColimitSheaf S s l)
    {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U)
    (ht : ∀ {j k : Over i} (a : k ⟶ j), IsIso (step S U a)) :
    IsIso (leg S s U l (Over.mk (𝟙 i))) := by
  let o := Over.mk (𝟙 i)
  let r : ∀ j : Over i, j ⟶ o := fun j => Over.homMk j.hom (Category.comp_id _)
  have he {j k : Over i} (a : k ⟶ j) : a ≫ r j = r k := Over.OverMorphism.ext (Over.w a)
  obtain ⟨hid,hcomp,hleg,huniv⟩ := (Q c S).2 F l hl i U hu
  have H (j : Over i) : IsIso (step S U (r j)) := ht _
  let m := fun j : Over i => inv (step S U (r j))
  obtain ⟨g,hg,uniq⟩ := huniv _ m (by
    intro j k a
    apply (cancel_epi (step S U (r j))).mp
    rw [← Category.assoc, ← hcomp,he]
    unfold m
    rw [IsIso.hom_inv_id, IsIso.hom_inv_id])
  refine ⟨g,?_,?_⟩
  · have hr : r o = 𝟙 o := Over.OverMorphism.ext rfl
    rw [hg]
    unfold m
    apply (cancel_epi (step S U (r o))).mp
    rw [IsIso.hom_inv_id, Category.comp_id, hr, hid]
  · obtain ⟨_,_,u⟩ := huniv _ (leg S s U l) (fun a => hleg a)
    refine (u _ ?_).trans (u _ (fun j => Category.comp_id _)).symm
    intro j
    rw [← Category.assoc,hg]
    unfold m
    exact (IsIso.inv_comp_eq _).mpr (hleg (r j)).symm

lemma appTransfer {X : Scheme.{u}} {V U : X.Etale} (e : V ≅ U)
    {F G : Sh X B} (f : F ⟶ G) (h : IsIso (f.hom.app (op V))) :
    IsIso (f.hom.app (op U)) := by
  have : IsIso (F.obj.map e.inv.op ≫ f.hom.app (op U)) := by
    rw [f.hom.naturality]; infer_instance
  exact IsIso.of_isIso_comp_left (F.obj.map e.inv.op) _

lemma leftIso {M N L : B} {f : M ⟶ N} {g : N ⟶ L} [IsIso g] (h : IsIso (f ≫ g)) : IsIso f :=
  IsIso.of_isIso_comp_right f g

lemma appOfLeg (Q : Formula D s B) (hl : ColimitSheaf S s l)
    {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U)
    (ht : ∀ {j k : Over i} (a : k ⟶ j), IsIso (step S U a)) :
    IsIso ((l i).hom.app (op U)) := by
  have h := legIso Q hl U hu ht
  have h' : IsIso (idProjection (D.map (𝟙 i)) (D.map_id _) U) := by
    generalize_proofs h
    generalize D.map (𝟙 i) = b at *
    subst b
    exact inferInstanceAs (IsIso ((EtaImages.changeId _).hom.app U))
  apply appTransfer (asIso (idProjection _ (D.map_id i) U))
  unfold leg at h
  exact leftIso h

variable {T : Scheme.{u}} (q : D ⟶ (Functor.const I).obj T)
omit [Category.{u} I] in
lemma appIso {X : Scheme.{u}} {F G : Sh X B} (f : F ⟶ G) [IsIso f] (V : X.Etale) :
    IsIso (f.hom.app (op V)) := by infer_instance

lemma pushedIso [HasLimitsOfSize.{u,u} B] [CompactSpace T] [QuasiSeparatedSpace T]
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    (Q : Formula D s B) (hl : ColimitSheaf S s l)
    (hs : ∀ {j k : I} (a : k ⟶ j), IsIso ((direct B c (q.app j)).map (S.tr a)))
    (i : I) : IsIso ((direct B c (q.app i)).map (l i)) := by
  let P := (Scheme.AffineEtale.Spec T).sheafPushforwardContinuous B
    (Scheme.AffineEtale.topology T) T.smallEtaleTopology
  have : P.IsEquivalence := EtaBasis.affineComparison T B
  let m := (direct B c (q.app i)).map (l i)
  suffices IsIso (P.map m) from isIso_of_reflects_iso m P
  suffices IsIso ((sheafToPresheaf _ _).map (P.map m)) from
    isIso_of_reflects_iso (P.map m) (sheafToPresheaf _ _)
  change IsIso (P.map m).hom
  suffices ∀ W, IsIso ((P.map m).hom.app W) from NatIso.isIso_of_isIso_app _
  intro W
  let V := (Scheme.AffineEtale.Spec T).obj W.unop
  have hv : qcqs T V := by
    have : IsAffine V.left := by change IsAffine (Spec W.unop.left.unop); infer_instance
    exact ⟨inferInstance,inferInstance⟩
  apply appOfLeg Q hl ((change (q.app i)).obj V) (EtaFiniteSite.qcqs_change (T := T) (q.app i) hv)
  intro j k a
  have e : q.app j.left = D.map j.hom ≫ q.app i :=
    (Category.comp_id _).symm.trans (q.naturality j.hom).symm
  have := hs a.left
  have hi : IsIso ((S.tr a.left).hom.app (op ((change (q.app j.left)).obj V))) :=
    appIso ((direct B c (q.app j.left)).map (S.tr a.left)) V
  have hstep : IsIso ((S.tr a.left).hom.app (op ((change (D.map j.hom)).obj ((change (q.app i)).obj V)))) := appTransfer ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
    _ _ _ e).app V) (S.tr a.left) hi
  unfold step
  exact IsIso.comp_isIso
end StageSections

namespace Transport
variable {B : Type (u+1)} [Category.{u} B] {c : continuousChange.{u}}
  [HasColimitsOfSize.{u,u} B] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B]
  (a : Adjoints B c)
  {W X Y Z T V : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {k : T ⟶ W} {l : V ⟶ X} {m : T ⟶ V} {t : T ⟶ Y} {r : V ⟶ Z}

lemma isoPaste (w : p ≫ f = q ≫ g) (v : m ≫ l = k ≫ p)
    (et : t = k ≫ q) (er : r = l ≫ f) (u : m ≫ r = t ≫ g)
    {F : Sh X B} {H : Sh V B} (y : F ⟶ (direct B c l).obj H) [IsIso y]
    [IsIso (Etale.baseChange (c := c) a w)] :
    IsIso ((direct B c q).map (pull a v y)) ↔
    IsIso ((Etale.baseChange (c := c) a u).app H) := by
  let x := 𝟙 ((direct B c f).obj F)
  have h : IsIso (pull a w x) := by unfold pull x; infer_instance
  have hj : IsIso (join x y er) := by unfold join x EtaFiniteSite.push; infer_instance
  have e : pull a u (join x y er) =
      pull a w x ≫ (direct B c q).map (pull a v y) ≫
        (directComp B c k q t et).hom.app ((inverseImage B m).obj H) :=
    pullJoin a w v x y et er
  have h1 : IsIso (pull a u (join x y er)) ↔ IsIso ((Etale.baseChange (c := c) a u).app H) :=
    isIso_comp_left_iff _ _
  rw [← h1, e, isIso_comp_left_iff, isIso_comp_right_iff]

end Transport

namespace FiniteSystem
open FiniteSite
variable {B : Type (u+1)} [Category.{u} B] {c : continuousChange.{u}}
  [HasColimitsOfSize.{u,u} B] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B]
  (a : Adjoints B c)
  {W X S T : Scheme.{u}} {f : X ⟶ S} (d : FiniteSystem f)
  {g : T ⟶ S} {p : W ⟶ X} {q : W ⟶ T} (h : IsPullback p q f g) (F : Sh X B)

def FiniteComparison (B : Type (u+1)) [Category.{u} B] [HasColimitsOfSize.{u,u} B]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B] : Prop :=
  ∀ (c : continuousChange.{u}) {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f], Comparison B c f

lemma transitionIso (hc : FiniteComparison B) {j k : d.I} (u : k ⟶ j) :
    IsIso ((direct B c ((d.toTarget g).app j)).map
      ((Transport.system a (d.toSource g) (PushSystem.system d.cone c F)).tr u)) := by
  have := d.fin j
  have := d.fin k
  have := hc c _ a (d.square g j)
  have := hc c _ a (d.square g k)
  have ht : IsIso ((PushSystem.system d.cone c F).tr u) :=
    inferInstanceAs (IsIso ((directComp B c _ _ _ (d.cone.w u).symm).inv.app F))
  exact (Transport.isoPaste a (d.square g j).w ((d.toSource g).naturality u).symm
    ((Category.comp_id _).symm.trans ((d.toTarget g).naturality u).symm)
    (d.natural u).symm (d.square g k).w ((PushSystem.system d.cone c F).tr u)).mpr
      (by infer_instance)

lemma comparisonOfFormula [HasLimitsOfSize.{u,u} B] [CompactSpace T] [QuasiSeparatedSpace T]
    (hc : FiniteComparison B)
    (hl : ColimitSheaf (PushSystem.system d.cone c F) d.cone (PushSystem.legs d.cone c F))
    (Q : Formula (d.overBase g) (d.baseCone h) B) :
    IsIso ((Etale.baseChange (c := c) a h.w).app F) := by
  have ht : ∀ i, IsFinite ((d.toTarget g).app i) := d.finite g
  have hco : ∀ i, CompactSpace ((d.overBase g).obj i) := fun i =>
    QuasiCompact.compactSpace_of_compactSpace (show _ ⟶ T from (d.toTarget g).app i)
  have hqs : ∀ i, QuasiSeparatedSpace ((d.overBase g).obj i) := fun i =>
    quasiSeparatedSpace_of_quasiSeparated (show _ ⟶ T from (d.toTarget g).app i)
  have w (i : d.I) : p ≫ d.cone.π.app i =
      (d.baseCone h).π.app i ≫ (d.toSource g).app i := (d.projectionSquare h i).w.symm
  have hcol := Transport.colimit (s := d.cone) (t := d.baseCone h) (b := p) a (d.toSource g) _ w _ hl
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := d.I)
  have := d.fin i
  have := hc c _ a (d.square g i)
  have hi : IsIso (PushSystem.legs d.cone c F i) := by unfold PushSystem.legs; infer_instance
  apply (Transport.isoPaste a (d.square g i).w (w i) (pullback.lift_snd ..).symm
    (d.fac i).symm h.w (PushSystem.legs d.cone c F i)).mp
  exact StageSections.pushedIso (d.toTarget g) Q hcol (fun u => transitionIso a d F hc u) i

def Continuity (B : Type (u+1)) [Category.{u} B] : Prop :=
  ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, IsAffine (D.obj i)] (s : Cone D), IsLimit s → Formula D s B

include d in
lemma affineComparison [HasLimitsOfSize.{u,u} B] [Balanced B] [IsAffine T]
    (hc : FiniteComparison B) (hf : Continuity B) :
    IsIso ((Etale.baseChange (c := c) a h.w).app F) := by
  have := d.affine
  have : ∀ {i j : d.I} (u : i ⟶ j), IsAffineHom (d.D.map u) := fun u => d.transition u
  have hb (i : d.I) : IsAffine ((d.overBase g).obj i) := by
    have hi : IsFinite (pullback.snd (d.p.app i) g) := d.finite g i
    exact isAffine_of_isAffineHom (pullback.snd (d.p.app i) g)
  have : ∀ {i j : d.I} (u : i ⟶ j), IsAffineHom ((d.overBase g).map u) :=
    fun u => by infer_instance
  exact comparisonOfFormula a d h F hc
    (PushSystem.colimit d.cone c F d.lim (hf d.D d.cone d.lim))
    (hf _ _ (d.baseLimit h))

end FiniteSystem

namespace Localize
variable {B : Type (u+1)} [Category.{u} B] {c : continuousChange.{u}}
  [HasColimitsOfSize.{u,u} B] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology B]
  (a : Adjoints B c)
  {W X Y Z T V : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {k : T ⟶ W} {m : T ⟶ V} {l : V ⟶ Y}
open TwoSquare

lemma etale [Abelian B] [Etale g] (h : IsPullback p q f g) :
    IsIso (Etale.baseChange (c := c) a h.w) := by
  have : Etale p := MorphismProperty.of_isPullback (P := @Etale) h.flip inferInstance
  apply EtaSlice.changeAdj (a p) (a g) (EtaSlice.resAdj B c p) (EtaSlice.resAdj B c g)
    _ (EtaSlice.resIso h B c)
  exact EtaSlice.resEq h B c

lemma paste (w : p ≫ f = q ≫ g) (v : k ≫ q = m ≫ l)
    {r : T ⟶ X} {t : V ⟶ Z} (hr : r = k ≫ p) (ht : t = l ≫ g)
    (u : r ≫ f = m ≫ t) (F : Sh X B) :
    IsIso ((Etale.baseChange (c := c) a u).app F) ↔
    IsIso ((inverseImage B l).map ((Etale.baseChange (c := c) a w).app F) ≫
      (Etale.baseChange (c := c) a v).app ((inverseImage B p).obj F)) := by
  subst r t
  have e := NatTrans.congr_app (EtaImages.rectangles B (c := c) a v.symm w.symm u.symm).2 F
  simp only [TwoSquare.vComp,TwoSquare.whiskerLeft,TwoSquare.whiskerRight,
    NatTrans.comp_app, CategoryTheory.Functor.associator_hom_app,
    CategoryTheory.Functor.associator_inv_app,CategoryTheory.Functor.whiskerRight_app,
    CategoryTheory.Functor.whiskerLeft_app, Category.id_comp, Category.comp_id] at e
  rw [e, isIso_comp_right_iff, isIso_comp_left_iff]

open FiniteSystem
variable [Abelian B] [HasLimitsOfSize.{u,u} B]

lemma throughAffine [IsIntegralHom f] [IsAffine Y]
    (hc : FiniteComparison B) (hf : Continuity B)
    (R : CommRingCat.{u}) (j : Spec R ⟶ Z) [IsOpenImmersion j]
    (v : Y ⟶ Spec R) (e : g = v ≫ j)
    (h : IsPullback p q f g) (F : Sh X B) :
    IsIso ((Etale.baseChange (c := c) a h.w).app F) := by
  subst g
  let s := IsPullback.of_hasPullback f j
  let b := h.of_right' s
  have := etale (c := c) a s
  apply (paste (c := c) a s.w b.w (s.lift_fst ..).symm rfl h.w F).mpr
  have := affineComparison (c := c) a (finiteSystem (pullback.snd f j)) b
    ((inverseImage B (pullback.fst f j)).obj F) hc hf
  infer_instance

lemma onOpen [IsIntegralHom f] (hc : FiniteComparison B) (hf : Continuity B)
    (h : IsPullback p q f g) (F : Sh X B) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ IsIso ((inverseImage B U.ι).map
      ((Etale.baseChange (c := c) a h.w).app F)) := by
  let i := Z.affineOpenCover.idx (g y)
  let j := Z.affineOpenCover.f i
  have hy : y ∈ g ⁻¹ᵁ j.opensRange := Z.affineOpenCover.covers (g y)
  obtain ⟨_,⟨V,hV,rfl⟩,hy',hv⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hy
    (g ⁻¹ᵁ j.opensRange).isOpen
  let U : Y.Opens := V
  have : IsAffine U := hV
  have hs : Set.range (U.ι ≫ g) ⊆ j.opensRange := by
    rintro _ ⟨z,rfl⟩
    exact hv z.property
  let v := IsOpenImmersion.lift j (U.ι ≫ g) hs
  let b := IsPullback.of_hasPullback q U.ι
  have hr := throughAffine (c := c) a hc hf _ j v (IsOpenImmersion.lift_fac _ _ _).symm
    (b.paste_horiz h) F
  have := etale (c := c) a b
  have ht := (paste (c := c) a h.w b.w rfl rfl (b.paste_horiz h).w F).mp hr
  exact ⟨U,hy',IsIso.of_isIso_comp_right _ ((Etale.baseChange (c := c) a b.w).app
    ((inverseImage B p).obj F))⟩

omit [Abelian B] [HasLimitsOfSize.{u,u} B] in
lemma detectOpen (hA : imageLaws B) (hd : Detects B) {F G : Sh Y B} (m : F ⟶ G)
    (hm : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ IsIso ((inverseImage B U.ι).map m)) :
    IsIso m := by
  choose U hu hi using hm
  let z : ∀ y, (U y : Scheme).carrier := fun y => ⟨y,hu y⟩
  let Ω := fun y => AlgebraicClosure ((U y : Scheme).residueField (z y))
  let b : ∀ y, Point (U y) (Ω y) := fun y =>
    Spec.map (CommRingCat.ofHom (algebraMap ((U y : Scheme).residueField (z y)) (Ω y))) ≫ (U y : Scheme).fromSpecResidueField (z y)
  have hb : (⋃ y, Set.range (b y ≫ (U y).ι)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    refine Set.mem_iUnion.mpr ⟨y,default,?_⟩
    unfold b
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact congrArg (U y).ι ((U y : Scheme).fromSpecResidueField_apply (z y) _)
  apply ((hd Y Ω _ hb).isIso_iff m).mpr
  intro y
  obtain ⟨e⟩ := (hA.2.1 (U y).ι).2.2 _ (b y)
  have : IsIso ((inverseImage B (U y).ι ⋙ (Scheme.pointSmallEtale (b y)).sheafFiber).map m) :=
    (Scheme.pointSmallEtale (b y)).sheafFiber.map_isIso ((inverseImage B (U y).ι).map m)
  exact transferIso e m

theorem comparison (hA : imageLaws B) (hd : Detects B)
    (hc : FiniteComparison B) (hf : Continuity B) : IntegralComparison B := by
  intro d X Z f h a W Y p q g hp
  have : ∀ F, IsIso ((Etale.baseChange (c := d) a hp.w).app F) :=
    fun F => detectOpen hA hd _ (onOpen (c := d) a hc hf hp F)
  exact NatIso.isIso_of_isIso_app _
end Localize

theorem groups : Specs.GeoVolumeTwo.EtaIntegral.groups.{u} := by
  apply groupsOfComparison Fibre.groups
  apply Localize.comparison.{u} EtaImages.groups.1 detectsAb
  · intro c X S f _
    exact (ETA03.groups c f).2.2.2
  · intro I _ _ D _ _ s hs
    exact (EtaFiniteSite.sections D s hs).1

theorem modules : Specs.GeoVolumeTwo.EtaIntegral.modules.{u} := by
  apply modulesOfComparison Fibre.modulesAll
  intro R _
  apply Localize.comparison (EtaImages.modules R).1 (detectsMod R)
  · intro c X S f _
    exact (ETA03.modules R c f).2.2.2
  · intro I _ _ D _ _ s hs
    exact (EtaFiniteSite.sections D s hs).2 R

end GeoVolumeTwo.EtaIntegral
