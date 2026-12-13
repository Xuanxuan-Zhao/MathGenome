import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice
import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

namespace GeoVolumeTwo.Etale.Cech
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)

def Covers : Prop :=
  Sieve.ofArrows (fun i => (V i).left) (fun i => (V i).hom) ∈ X.smallEtaleTopology U


abbrev intersection (n : ℕ) (a : Fin (n+1) → ι) : X.Etale :=
  (∏ᶜ (V ∘ a) : Over U).left

variable {A : Type (u+1)} [Category.{u} A] [Abelian A] [HasProducts.{u} A]
  [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  [∀ T : Scheme.{u}, EnoughInjectives (Sh T A)]

abbrev cochains (P : X.Etaleᵒᵖ ⥤ A) :=
  (cechComplexFunctor V).obj ((Over.forget U).op ⋙ P)

def chains [HasCoproducts.{u} (Sh X A)] (L : Type u ⥤ A) : SimplicialObject.Augmented (Sh X A) where
  left := (FormalCoproduct.mk _ V).cech ⋙ (FormalCoproduct.eval _ _).obj
    (Over.forget U ⋙ yoneda ⋙ (Functor.whiskeringRight _ _ _).obj L ⋙
      presheafToSheaf X.smallEtaleTopology A)
  right := (presheafToSheaf X.smallEtaleTopology A).obj (yoneda.obj U ⋙ L)
  hom := {
    app := fun n => Sigma.desc fun i => (presheafToSheaf X.smallEtaleTopology A).map
      (Functor.whiskerRight (yoneda.map (((FormalCoproduct.mk _ V).cech.obj n).obj i).hom) L)
    naturality := by
      intro n m f
      dsimp
      ext i : 1
      simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.comp_id]
      rw [← Functor.map_comp, ← Functor.whiskerRight_comp, ← yoneda.map_comp, Over.w]
  }

instance signs : ComplexShape.TensorSigns (.up ℕ) where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; lia
  add_rel p q r (hpq : p + 1 = q) := by dsimp; lia
  ε'_succ := by
    rintro p _ rfl
    dsimp
    rw [pow_add, pow_one, mul_neg, mul_one]

abbrev rows (A : Type (u+1)) [Category.{u} A] [Abelian A] [HasProducts.{u} A] :=
  sheafToPresheaf X.smallEtaleTopology A ⋙
    (Functor.whiskeringLeft _ _ A).obj (Over.forget U).op ⋙ cechComplexFunctor V

instance rowZero : (rows V A).PreservesZeroMorphisms where
  map_zero F G := by
    ext n : 1
    dsimp [rows, cechComplexFunctor]
    ext i : 1
    simp

abbrev doubleComplex {F : Sh X A} (I : InjectiveResolution F) :=
  ((rows V A).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

def computes [HasCoproducts.{0} A] (F : Sh X A) : Prop :=
  ∀ I : InjectiveResolution F, ∀ n : ℕ,
    Nonempty ((HomologicalComplex₂.total (doubleComplex V I) (.up ℕ)).homology n ≅
      ((classes A X n).obj F).obj (op U))

def detects (F : Sh X A) (q : ℕ) : Prop :=
  let P := (classes A X q).obj F
  Mono (Pi.lift fun i => P.map (V i).hom.op)

def test (F : Sh X A) : Prop :=
  ∀ q : ℕ, 0 < q →
    (∀ b : ℕ, 0 < b → b < q → ∀ n a,
      IsZero (((classes A X b).obj F).obj (op (intersection V n a)))) →
    (cochains V F.obj).ExactAt q → detects V F q

def basis (B : ObjectProperty X.Etale) (finiteOnly : Bool) : Prop :=
  ∀ U, B U → ∀ S : Sieve U, S ∈ X.smallEtaleTopology U →
    ∃ (ι : Type u) (V : ι → Over U), Covers V ∧
      (finiteOnly = true → Finite ι) ∧ (∀ i, S (V i).hom) ∧
      (∀ i, B (V i).left) ∧ ∀ n a, B (intersection V n a)

def allTests (F : Sh X A) : Prop :=
  ∀ {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → test V F

def criterion (F : Sh X A) : Prop :=
  ∀ (B : ObjectProperty X.Etale) (finiteOnly : Bool), basis B finiteOnly →
    (∀ {U : X.Etale}, B U → ∀ {ι : Type u} (V : ι → Over U), Covers V →
      (finiteOnly = true → Finite ι) → (∀ i, B (V i).left) →
      (∀ n a, B (intersection V n a)) →
      ∀ q : ℕ, 0 < q → (cochains V F.obj).ExactAt q) →
    ∀ U, B U → ∀ q : ℕ, 0 < q → IsZero (((classes A X q).obj F).obj (op U))

def mv (F : Sh X A) : Prop :=
  ∀ {U Y Z : X.Etale} (f : Y ⟶ U) (g : Z ⟶ U) [Mono f] [Mono g],
    Set.range f.left ∪ Set.range g.left = Set.univ →
    let P := fun n => (classes A X n).obj F
    let a := fun n => biprod.lift ((P n).map f.op) ((P n).map g.op)
    let b := fun n => biprod.desc ((P n).map (pullback.fst f g).op)
      (-((P n).map (pullback.snd f g).op))
    Mono (a 0) ∧ ∀ n, ∃ δ : (P n).obj (op (pullback f g)) ⟶ (P (n+1)).obj (op U),
      (∃ h, (ShortComplex.mk (a n) (b n) h).Exact) ∧
      (∃ h, (ShortComplex.mk (b n) δ h).Exact) ∧
      (∃ h, (ShortComplex.mk δ (a (n+1)) h).Exact)

local instance coproducts : HasCoproducts.{u} (Sh X A) := by
  intro J
  change HasColimitsOfShape (Discrete J) (Sheaf X.smallEtaleTopology A)
  haveI : HasColimitsOfShape (Discrete J) A := inferInstance
  haveI : HasWeakSheafify X.smallEtaleTopology A := inferInstance
  exact Sheaf.instHasColimitsOfShape

def resolution (L : Type u ⥤ A) : Prop :=
  QuasiIso (AlgebraicTopology.AlternatingFaceMapComplex.ε.app (chains V L))

end GeoVolumeTwo.Etale.Cech

namespace Specs.GeoVolumeTwo.EtaCech
open _root_.GeoVolumeTwo.Etale.Cech

def finiteBasis : Prop := ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X],
  basis (qcqs X) true

def chainsAb : Prop := ∀ (X : Scheme.{u}),
  ∀ {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → resolution V AddCommGrpCat.free

def rowsAb : Prop := ∀ (X : Scheme.{u}),
  ∀ (F : AbSheaf X) [Injective F] {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → ∀ n : ℕ, 0 < n → (cochains V F.obj).ExactAt n

def totalAb : Prop := ∀ (X : Scheme.{u}),
  ∀ (F : AbSheaf X) {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → computes V F

def restrictionAb : Prop := ∀ (X : Scheme.{u}),
  ∀ F : AbSheaf X, allTests F

def acyclicAb : Prop := ∀ (X : Scheme.{u}),
  ∀ F : AbSheaf X, criterion F

def inductionAb : Prop := ∀ (X : Scheme.{u}),
  ∀ F : AbSheaf X, allTests F → criterion F

def mayerVietorisAb : Prop := ∀ (X : Scheme.{u}),
  ∀ F : AbSheaf X, mv F

def chainsMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → resolution V (ModuleCat.free R)

def rowsMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ (F : ModSheaf X R) [Injective F] {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → ∀ n : ℕ, 0 < n → (cochains V F.obj).ExactAt n

def totalMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ (F : ModSheaf X R) {U : X.Etale} {ι : Type u} (V : ι → Over U), Covers V → computes V F

def restrictionMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ F : ModSheaf X R, allTests F

def acyclicMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ F : ModSheaf X R, criterion F

def inductionMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ F : ModSheaf X R, allTests F → criterion F

def mayerVietorisMod : Prop := ∀ (R : Type u) [CommRing R] (X : Scheme.{u}),
  ∀ F : ModSheaf X R, mv F
end Specs.GeoVolumeTwo.EtaCech
