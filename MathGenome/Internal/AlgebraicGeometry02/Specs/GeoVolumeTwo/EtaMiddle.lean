import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.ULift
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCyclicBoundary
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Cyclic GeoVolumeTwo.Etale.Coefficients
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
namespace GeoVolumeTwo.Etale.Middle

abbrev HA {X : Scheme.{u}} (A : AbSheaf X) (n : ℕ) := (Derived.H AddCommGrpCat.{u} X n).obj A

def sectionMap {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (G : C ⥤ D) [G.Additive] (A : C) : G.obj A ⟶ (higher G 0).obj A :=
  let K : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj A, 0, inferInstance⟩
  let L : CochainComplex.Plus D := ⟨(CochainComplex.singleFunctor D 0).obj (G.obj A), 0, inferInstance⟩
  (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).inv.app (G.obj A) ≫
    (homologyFunctor D 0).map (Q.map (X := L) (Y := G.mapCochainComplexPlus.obj K)
      (ObjectProperty.homMk ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app A)) ≫
      G.rightDerivedFunctorPlusUnit.app K)

variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l))] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]

abbrev Comparison := ∀ n : ℕ, Derived.H (ModuleCat.{u} 𝕂ₗ) X n ⋙ underlying 𝕂ₗ ≅ U ⋙ Derived.H AddCommGrpCat.{u} X n

def Standard (c : Comparison X l) : Prop :=
  (∀ A : D, (underlying 𝕂ₗ).map (sectionMap (sections (ModuleCat.{u} 𝕂ₗ) X) A) ≫ (c 0).hom.app A =
    sectionMap (sections AddCommGrpCat.{u} X) ((U).obj A)) ∧
  ∀ (A : D) (n : ℕ) (r : 𝕂ₗ) (x : (Derived.H (ModuleCat.{u} 𝕂ₗ) X n).obj A),
    (c n).hom.app A (r • x) =
      (Derived.H AddCommGrpCat.{u} X n).map ((U).map (r.down.val • 𝟙 A)) ((c n).hom.app A x)

def transport (c : Comparison X l) {A : D} {B : AbSheaf X} (i : (U).obj A ≅ B) (n : ℕ) :
    (underlying 𝕂ₗ).obj ((Derived.H (ModuleCat.{u} 𝕂ₗ) X n).obj A) ≅ HA B n :=
  (c n).app A ≪≫ (Derived.H AddCommGrpCat.{u} X n).mapIso i

def Connects (c : Comparison X l) : Prop :=
  ∀ (E : ShortComplex D) (h : E.ShortExact),
    ∃ h' : (E.map U).ShortExact,
    (underlying 𝕂ₗ).map ((homologyFunctor (ModuleCat.{u} 𝕂ₗ) 0).homologySequenceδ
      ((RGamma (ModuleCat.{u} 𝕂ₗ) X).mapTriangle.obj (triangle h)) 1 2 rfl) ≫ (c 2).hom.app E.X₁ =
    (c 1).hom.app E.X₃ ≫ (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ
      ((RGamma AddCommGrpCat.{u} X).mapTriangle.obj (triangle h')) 1 2 rfl

variable [m₀ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l))] [h₀ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l))]
structure Data where
  S : Descent (ModuleCat.{u} 𝕂ₗ)
  T : Descent D
  add : (constantMod X 𝕂ₗ).Additive
  adj : letI := add
        derive (constantMod X 𝕂ₗ) ⊣ RGamma (ModuleCat.{u} 𝕂ₗ) X
  e : letI := add
      (derive (constantMod X 𝕂ₗ)).prod (derive (constantMod X 𝕂ₗ)) ⋙ T.derived ≅
        S.derived ⋙ derive (constantMod X 𝕂ₗ)
  s : letI := add
      ∀ i, gen D i ≅ (derive (constantMod X 𝕂ₗ)).obj (generator 𝕂ₗ i)
  w : generator 𝕂ₗ 0 ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj (gen D 0)
  laws : letI := add
         Cup.Normalized X 𝕂ₗ S T adj e s ∧ SectionOne X 𝕂ₗ w ∧ Laws 𝕂ₗ S T adj e s w

def Matches (c : Comparison X l) (t : Data X l) (A : D) {B : AbSheaf X} (i : (U).obj A ≅ B) : Prop :=
  letI := t.add
  ∀ (P' : Torsor B) {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
    ∀ (s : ∀ j, Pts P' (V j).left),
    ∃ (x : (P 𝕂ₗ V).X 1 ⟶ A) (hx : Closed (P 𝕂ₗ V) 1 x) (a : Class 𝕂ₗ A 1),
      CechCup.Represents 𝕂ₗ V 1 x hx a ∧
      (∀ z : Fin 2 → ι,
        let W := Cech.intersection V 1 z
        let j := Sigma.ι (fun b => (lin 𝕂ₗ X).obj (yoneda.obj (Cech.intersection V 1 b))) z
        let v := (toSheafify X.smallEtaleTopology (yoneda.obj W ⋙ ModuleCat.free 𝕂ₗ)).app
          (op W) (ModuleCat.freeMk (X := (W ⟶ W)) (𝟙 W))
        i.hom.hom.app (op W) ((j ≫ x).hom.app (op W) v) =
          difference P' V s (z 0) (z 1) W (Pi.π (V ∘ z) 0).left (Pi.π (V ∘ z) 1).left) ∧
      CechImage V (difference P' V s)
        ((transport X l c i 1).hom (globalClass 𝕂ₗ t.adj t.s a))

abbrev Pairing (d : rootsDescent.{u}) :=
  ∀ p q : ℕ, HA (Λ X l) p → HA (rootsSheaf d X l) q → HA (rootsSheaf d X l) (p+q)

def UnitIdentification (i : (U).obj (𝟙_ D) ≅ Λ X l) : Prop :=
  ∀ (W : X.Etale) (r : 𝕂ₗ),
    i.hom.hom.app (op W) ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} 𝕂ₗ)))).app (op W) r) =
      (toSheafify X.smallEtaleTopology (cyclicPre X l)).app (op W) r

def IsCup (d : rootsDescent.{u}) (c : Comparison X l) (t : Data X l)
    (i : (U).obj (𝟙_ D) ≅ Λ X l) (A : D) (j : (U).obj A ≅ rootsSheaf d X l)
    (m : Pairing X l d) : Prop :=
  letI := t.add
  let φ := targetMap t.T (𝟙_ D) A 0 0 0 rfl
  IsIso φ ∧
  ∀ (p q : ℕ)
    (f : generator 𝕂ₗ p ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj (gen D 0))
    (g : generator 𝕂ₗ q ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj ((singleFunctor D 0).obj A)),
    ∃ z : (Derived.H (ModuleCat.{u} 𝕂ₗ) X (p+q)).obj ((𝟙_ D) ⊗ A),
      ((Cup.H 𝕂ₗ (↑(p+q) : ℤ)).map ((RGamma (ModuleCat.{u} 𝕂ₗ) X).map φ)).hom z =
        Classes.recast 𝕂ₗ (Nat.cast_add (R := ℤ) p q)
          (K := (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj
            (t.T.derived.obj (gen D 0, (singleFunctor D 0).obj A)))
          (evalPlus 𝕂ₗ (p+q : ℤ) (cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) p q f g)) ∧
      m p q ((transport X l c i p).hom (evalPlus 𝕂ₗ p f))
        ((transport X l c j q).hom (evalPlus 𝕂ₗ q g)) =
        (transport X l c j (p+q)).hom (((Derived.H (ModuleCat.{u} 𝕂ₗ) X (p+q)).map (λ_ A).hom).hom z)

def BoundaryFormula (d : rootsDescent.{u}) (c : continuousChange.{u})
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (m : Pairing X l d) : Prop :=
  ∀ a : H1 (Λ X l), a ≠ 0 → ∀ P' : Torsor (Λ X l), HasClass P' a →
    ∀ (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Cyclic.Realizes P' Y r →
    let M := (Transfer.F c Y.hom).obj (rootsSheaf d Y.left l)
    let B := rootsSheaf d X l
    ∃ (σ : M ⟶ M) (b : M ⟶ B) (N : AbSheaf X) (π : M ⟶ N)
      (v : B ⟶ N) (w : N ⟶ B) (hw : v ≫ w = 0)
      (h : (ShortComplex.mk v w hw).ShortExact),
      (∀ (W : X.Etale) (x : Roots l (pullback W.hom Y.hom)),
        (show Roots l (pullback W.hom Y.hom) from σ.hom.app (op W) x) =
          resRoot l (pullback.map W.hom Y.hom W.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
            (𝟙 _) (by simp) (by simp)) x) ∧
      Transfer.SheetSum d c Y.hom l b ∧
      Epi π ∧ (∃ e, (ShortComplex.mk (power (σ - 𝟙 M) 2) π e).Exact) ∧
      (σ - 𝟙 M) ≫ π = b ≫ v ∧ π ≫ w = b ∧
      (∃ (L : D) (f : A ⟶ L) (g : L ⟶ A) (e : f ≫ g = 0) (k : (U).obj L ≅ N),
        (ShortComplex.mk f g e).ShortExact ∧
        (U).map f ≫ k.hom = j.hom ≫ v ∧ (U).map g ≫ j.hom = k.hom ≫ w) ∧
      ∀ y : H1 B, m 1 1 a y = Cyclic.delta h y

def Conclusion (d : rootsDescent.{u}) (c : continuousChange.{u}) : Prop :=
  ∃ (e : Comparison X l) (t : Data X l) (i : (U).obj (𝟙_ D) ≅ Λ X l)
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (m : Pairing X l d),
    Standard X l e ∧ Connects X l e ∧ UnitIdentification X l i ∧
    Matches X l e t _ i ∧ Matches X l e t A j ∧ IsCup X l d e t i A j m ∧
    BoundaryFormula X l d c A j m ∧
    ∀ a : H1 (Λ X l), a ≠ 0 → Function.Surjective (m 1 1 a)

end GeoVolumeTwo.Etale.Middle

namespace Specs.GeoVolumeTwo.EtaMiddle
open _root_.GeoVolumeTwo.Etale.Middle
def result : Prop := ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] [ConnectedSpace X],
    topologicalKrullDim X = 1 → ∀ (l : ℕ) [Fact l.Prime], IsUnit (l : k) →
    ∃ (_ : EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l)))
      (_ : ∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l)))
      (_ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l)))
      (_ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l))),
      Middle.Conclusion X l d c
end Specs.GeoVolumeTwo.EtaMiddle
