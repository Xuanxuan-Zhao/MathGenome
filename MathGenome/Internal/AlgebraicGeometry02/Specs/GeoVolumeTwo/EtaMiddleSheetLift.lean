import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.ULift
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCyclicBoundary
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleNerve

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
open GeoVolumeTwo.Etale.MiddleNerve
namespace Specs.GeoVolumeTwo.EtaMiddleSheetLift
def result : Prop := ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [IsProper p] [Smooth p] [ConnectedSpace X],
    topologicalKrullDim X = 1 → ∀ (l : ℕ) [Fact l.Prime], IsUnit (l : K) →
    ∀ (T : Torsor (Λ X l)) (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)), Cyclic.Realizes T Y r →
    let R := cyclicCoefficients X l
    let D := ModSheaf X R
    let U := Coefficients.drop R X
    let M := (Transfer.F c Y.hom).obj (rootsSheaf d Y.left l)
    let B := rootsSheaf d X l
    ∀ (σ : M ⟶ M) (b : M ⟶ B) (E : AbSheaf X) (π : M ⟶ E)
      (v : B ⟶ E) (w : E ⟶ B) (hw : v ≫ w = 0),
      (ShortComplex.mk v w hw).ShortExact →
      (∀ (W : X.Etale) (x : Roots l (pullback W.hom Y.hom)),
        (show Roots l (pullback W.hom Y.hom) from σ.hom.app (op W) x) =
          resRoot l (pullback.map W.hom Y.hom W.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
            (𝟙 _) (by simp) (by simp)) x) →
      Transfer.SheetSum d c Y.hom l b →
      Epi π → (∃ e, (ShortComplex.mk (power (σ - 𝟙 M) 2) π e).Exact) →
      (σ - 𝟙 M) ≫ π = b ≫ v → π ≫ w = b →
      ∀ (A L : D) (i : U.obj (𝟙_ D) ≅ Λ X l) (j : U.obj A ≅ B) (k : U.obj L ≅ E),
      (∀ (W : X.Etale) (a : R),
        i.hom.hom.app (op W) ((toSheafify X.smallEtaleTopology
          ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} R)))).app (op W) a) =
          (toSheafify X.smallEtaleTopology (cyclicPre X l)).app (op W) a) →
      ∀ (f : A ⟶ L) (g : L ⟶ A) (e : f ≫ g = 0),
      (ShortComplex.mk f g e).ShortExact →
      U.map f ≫ k.hom = j.hom ≫ v → U.map g ≫ j.hom = k.hom ≫ w →
      ∀ (Q : Torsor B) {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ (s : ∀ a, Pts T (V a).left) (t : ∀ a, Pts Q (V a).left)
        (x : (P R V).X 1 ⟶ 𝟙_ D) (y : (P R V).X 1 ⟶ A),
      Closed (P R V) 1 x → Closed (P R V) 1 y →
      Differences R V i T s x → Differences R V j Q t y →
      ∃ u : (P R V).X 1 ⟶ L, u ≫ g = y ∧
        (P R V).d 2 1 ≫ u = (aw R V 1 1 2 rfl x y ≫ (λ_ A).hom) ≫ f
end Specs.GeoVolumeTwo.EtaMiddleSheetLift
