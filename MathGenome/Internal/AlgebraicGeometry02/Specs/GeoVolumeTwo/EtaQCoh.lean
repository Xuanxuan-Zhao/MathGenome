import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES01

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
open SchemeFoundations.LineBundleSpecs (unit)
open AdvancedHomologicalAlgebra.SheafTheory
open scoped TensorProduct
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.QC
variable (X : Scheme.{u})

abbrev functions := ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ)
abbrev O := functions X ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
abbrev sheaf (h : Presheaf.IsSheaf X.smallEtaleTopology (O X)) : AbSheaf X := ⟨O X,h⟩

abbrev algebraAt (U : X.Etaleᵒᵖ) : Algebra Γ(X, ⊤) Γ(U.unop.left, ⊤) := U.unop.hom.appTop.hom.toAlgebra

def algebras : X.Etaleᵒᵖ ⥤ CommAlgCat.{u} Γ(X, ⊤) where
  obj U := letI := algebraAt X U; CommAlgCat.of _ Γ(U.unop.left, ⊤)
  map {U V} f := by
    letI := algebraAt X U
    letI := algebraAt X V
    exact CommAlgCat.ofHom {
      toRingHom := f.unop.left.appTop.hom
      commutes' := fun r => DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom ((Scheme.Hom.comp_appTop f.unop.left U.unop.hom).symm.trans
          (congrArg Scheme.Hom.appTop f.unop.w))) r }
  map_id U := by ext; rfl
  map_comp f g := by ext; rfl

/-- On the affine basis the associated module has values Γ(U) ⊗ M. -/
abbrev associated (M : ModuleCat.{u} Γ(X, ⊤)) : AbSheaf X :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat).obj
    (algebras X ⋙ AmitsurComplexSpec.tensorCoefficients _ M ⋙ forget₂ _ AddCommGrpCat)

abbrev et (n : ℕ) := (Derived.sections AddCommGrpCat.{u} X).rightDerived n
abbrev zar (n : ℕ) := (abelianSections X.toTopCat ⊤).rightDerived n
abbrev Z := (SheafOfModules.toSheaf X.ringCatSheaf).obj (unit X)

section
variable {C D T : Type*} [Category* C] [Category* D] [Category* T]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf K AddCommGrpCat.{u})]

abbrev ev (J : GrothendieckTopology C) (U : C) :=
  sheafToPresheaf J AddCommGrpCat.{u} ⋙ (evaluation _ _).obj (op U)

instance evAdd (U : C) : (ev.{u} J U).Additive where
  map_add := by intros; rfl

/-- A map induced on derived global sections by a lift of a coefficient map.
The comparison is required on the entire diagram, including restrictions. -/
def induces (F : Sheaf J AddCommGrpCat.{u}) (G : Sheaf K AddCommGrpCat.{u})
    (a : T ⥤ C) (b : T ⥤ D) (t : T) {U : C} {V : D} (r : a.obj t ⟶ U) (s : V ⟶ b.obj t)
    (m : ∀ i, F.obj.obj (op (a.obj i)) ⟶ G.obj.obj (op (b.obj i)))
    (n : ℕ) (v : ((ev J U).rightDerived n).obj F ⟶ ((ev K V).rightDerived n).obj G) : Prop :=
  ∃ (I : InjectiveResolution F) (L : InjectiveResolution G)
    (l : ∀ q : ℕ, a.op ⋙ (I.cocomplex.X q).obj ⟶ b.op ⋙ (L.cocomplex.X q).obj)
    (g : ((ev J U).mapHomologicalComplex _).obj I.cocomplex ⟶
      ((ev K V).mapHomologicalComplex _).obj L.cocomplex),
    (∀ i, (I.ι.f 0).hom.app (op (a.obj i)) ≫ (l 0).app (op i) =
      m i ≫ (L.ι.f 0).hom.app (op (b.obj i))) ∧
    (∀ q j, (l q) ≫ Functor.whiskerLeft b.op (L.cocomplex.d q j).hom =
      Functor.whiskerLeft a.op (I.cocomplex.d q j).hom ≫ l j) ∧
    (∀ q, g.f q = (I.cocomplex.X q).obj.map r.op ≫ (l q).app (op t) ≫
      (L.cocomplex.X q).obj.map s.op) ∧
    v = (I.isoRightDerivedObj (ev J U) n).hom ≫ HomologicalComplex.homologyMap g n ≫
      (L.isoRightDerivedObj (ev K V) n).inv
end

def opens : X.Opens ⥤ X.Etale where
  obj U := Scheme.Etale.mk U.ι
  map i := MorphismProperty.Over.homMk (X.homOfLE i.le) (by simp) trivial
  map_id U := by apply MorphismProperty.Over.Hom.ext; exact Scheme.homOfLE_rfl _ _
  map_comp i j := by apply MorphismProperty.Over.Hom.ext; exact (X.homOfLE_homOfLE i.le j.le).symm

abbrev addForget := forget₂ CommRingCat.{u} RingCat ⋙ forget₂ RingCat AddCommGrpCat
abbrev ok := Presheaf.IsSheaf X.smallEtaleTopology (O X)

def compares (h : ok X) (n : ℕ)
    (v : (et X n).obj (sheaf X h) ⟶ (zar X n).obj (Z X)) : Prop :=
  induces (sheaf X h) (Z X) (opens X) (𝟭 _) ⊤
    (U := identityObject X) (V := ⊤)
    (MorphismProperty.Over.homMk (⊤ : X.Opens).ι (by simp [identityObject]; rfl) trivial)
    (𝟙 _) (fun U => addForget.map U.topIso.hom) n v

variable {X} {Y : Scheme.{u}}
def etPull (f : Y ⟶ X) (h : ok X) (k : ok Y) (n : ℕ)
    (v : (et X n).obj (sheaf X h) ⟶ (et Y n).obj (sheaf Y k)) : Prop :=
  induces (sheaf X h) (sheaf Y k) (𝟭 _) (change f) (identityObject X)
    (𝟙 _) (overIdentity f).inv (fun U => addForget.map (pullback.fst U.hom f).appTop) n v

def zPull (f : Y ⟶ X) (n : ℕ) (v : (zar X n).obj (Z X) ⟶ (zar Y n).obj (Z Y)) : Prop :=
  induces (Z X) (Z Y) (𝟭 _) (TopologicalSpace.Opens.map f.base) ⊤
    (U := ⊤) (V := ⊤) (𝟙 _) (𝟙 _) (fun U => addForget.map (f.app U)) n v

variable {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)
abbrev coh := (baseCohomology p ⊤ n).obj (unit X)
abbrev underlying := (forget₂ (ModuleCat.{u} k) AddCommGrpCat).obj (coh p n)

structure Model where
  h : ok X
  e : (et X n).obj (sheaf X h) ≅ (zar X n).obj (Z X)
  canonical : compares X h n e.hom
  z : (zar X n).obj (Z X) ≅ underlying p n
  finite : Module.Finite k (coh p n)
  vanishes : 1 < n → Subsingleton (coh p n)
  scalar : ∀ a : k, ∃ t : sheaf X h ⟶ sheaf X h,
    (∀ (U : X.Etale) (x : Γ(U.left, ⊤)), t.hom.app (op U) x =
      (show Γ(U.left, ⊤) from ((Scheme.ΓSpecIso _).inv ≫ (U.hom ≫ p).appTop) a) * x) ∧
    ∀ x, (e.hom ≫ z.hom) ((et X n).map t x) = a • (show coh p n from (e.hom ≫ z.hom) x)

variable {p n}
def Frob (M : Model p n) (l : ℕ) (t : sheaf X M.h ⟶ sheaf X M.h) : Prop :=
  (∀ (U : X.Etale) (x : Γ(U.left, ⊤)), t.hom.app (op U) x = x ^ l) ∧
  (∃ s : Z X ⟶ Z X, (∀ (U : X.Opens) (x : Γ(X, U)), s.hom.app (op U) x = x ^ l) ∧
    (et X n).map t ≫ M.e.hom = M.e.hom ≫ (zar X n).map s) ∧
  let d := M.z.inv ≫ M.e.inv ≫ (et X n).map t ≫ M.e.hom ≫ M.z.hom
  ∀ (a : k) (x : coh p n), d (a • x) = a ^ l • (show coh p n from d x)

variable (M : Model p n) (K : Type u) [Field K] [Algebra k K]
abbrev specMap := Spec.map (CommRingCat.ofHom (algebraMap k K))

def extendsTo (N : Model (pullback.snd p (specMap (k := k) K)) n) : Prop :=
  let f := pullback.fst p (specMap (k := k) K)
  ∃ (a : (et X n).obj (sheaf X M.h) ⟶ (et _ n).obj (sheaf _ N.h))
    (b : (zar X n).obj (Z X) ⟶ (zar _ n).obj (Z (pullback p (specMap (k := k) K))))
    (d : (K ⊗[k] coh p n) ≃ₗ[K] coh (pullback.snd p (specMap (k := k) K)) n),
    etPull f M.h N.h n a ∧ zPull f n b ∧ a ≫ N.e.hom = M.e.hom ≫ b ∧
    (∀ x : coh p n, (M.z.inv ≫ b ≫ N.z.hom) x = d (1 ⊗ₜ[k] x)) ∧
    ∀ l : ℕ, Nat.Prime l → CharP k l → ∃ t s, Frob M l t ∧ Frob N l s ∧
      (et X n).map t ≫ a = a ≫ (et _ n).map s

end GeoVolumeTwo.Etale.QC

namespace Specs.GeoVolumeTwo.EtaQCoh
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Etale.QC

def affineBasis : Prop := ∀ (X : Scheme.{u}),
  Cech.basis (X := X) (fun U => IsAffine U.left) true

def affine : Prop := ∀ (X : Scheme.{u}) [IsAffine X] (M : ModuleCat.{u} Γ(X, ⊤))
    (n : ℕ), 0 < n → IsZero ((Derived.H AddCommGrpCat.{u} X n).obj (associated X M))

def structureSheaf : Prop := ∀ X : Scheme.{u}, ok X

def finite : Prop := ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)), IsSmoothProjectiveCurve p →
    ∀ n : ℕ, Module.Finite k (coh p n)

def curves : Prop := ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)), IsSmoothProjectiveCurve p →
    ∀ n : ℕ, ∃ M : Model p n,
      (∀ l : ℕ, Nat.Prime l → CharP k l → ∃ t, Frob M l t) ∧
      ∀ (K : Type u) [Field K] [Algebra k K], ∃ N, extendsTo M K N

end Specs.GeoVolumeTwo.EtaQCoh
