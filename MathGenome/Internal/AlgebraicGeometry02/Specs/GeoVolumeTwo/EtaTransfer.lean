import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA03

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Picard GeoVolumeTwo.Etale.Trace
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
namespace GeoVolumeTwo.Etale.Transfer
variable {X Y : Scheme.{u}} (d : rootsDescent.{u}) (c : continuousChange.{u}) (f : Y ⟶ X)
abbrev F := direct AddCommGrpCat.{u} c f
abbrev NormMap (n : ℕ) := (F c f).obj (rootsSheaf d Y n) ⟶ rootsSheaf d X n

def SheetSum (n : ℕ) (a : NormMap d c f n) : Prop :=
  ∀ (U : X.Etale) (I : Type u) [Fintype I] (i : I → (U.left ⟶ pullback U.hom f)),
    (∀ j, i j ≫ pullback.fst U.hom f = 𝟙 _) →
    (∀ x : U.left, Function.Injective (fun j => i j x)) →
    (∀ z : (pullback U.hom f : Scheme.{u}), ∃ j, i j (pullback.fst U.hom f z) = z) →
    ∀ x : Roots n (pullback U.hom f),
      (show Roots n U.left from a.hom.app (op U) x) = ∑ j, resRoot n (i j) x

abbrev ExactUnit := IsIso (F c f).rightDerivedFunctorPlusUnit
abbrev CompIso := IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f))

def cohom (h : ExactUnit c f) (n : ℕ) (a : NormMap d c f n) (q : ℕ) :
    (H AddCommGrpCat.{u} Y q).obj (rootsSheaf d Y n) ⟶
      (H AddCommGrpCat.{u} X q).obj (rootsSheaf d X n) :=
  (homologyFunctor AddCommGrpCat.{u} q).map
    ((comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)).app (Low.one (rootsSheaf d Y n)) ≫
      (RGamma AddCommGrpCat.{u} X).map ((Low.onSingle (F c f) h _).hom ≫
        (singleFunctor _ 0).map a))

def orderAt [IsIntegral X] [IsLocallyNoetherian X] (D : CartierDiv X) (x : X) : ℤ :=
  Scheme.ord (D.toMul.val ⟨x,trivial⟩).out.val x

def NormPic (e : ∀ T : Scheme.{u}, Pic T ≃ H1 (Gm d T))
    (h : ExactUnit c f) (a : NormMap d c f 0)
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] : Prop :=
  ∀ L : LineBundle Y, ∃ M : LineBundle X,
    cohom d c f h 0 a 1 (e Y (picClass L)) = e X (picClass M) ∧
    lineBundleDegree p M = lineBundleDegree (f ≫ p) L ∧
    ∀ D : CartierDiv Y, Nonempty (associatedModule D ≅ L.val) →
      ∃ E : CartierDiv X, Nonempty (associatedModule E ≅ M.val) ∧
        ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val

def Conclusion (e : ∀ T : Scheme.{u}, Pic T ≃ H1 (Gm d T))
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) (l : ℕ) : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsIntegral Y) (_ : IsLocallyNoetherian X)
    (_ : IsLocallyNoetherian Y) (_ : CompIso c f) (h : ExactUnit c f)
    (a : NormMap d c f 0) (b : NormMap d c f l),
    SheetSum d c f 0 a ∧ SheetSum d c f l b ∧
    (F c f).map (kummerIn d Y l) ≫ a = b ≫ kummerIn d X l ∧
    (F c f).map (kummerPower d Y l) ≫ a = a ≫ kummerPower d X l ∧
    NormPic d c f e h a p ∧
    (∀ w v (s : (Sequence d Y l w).ShortExact) (t : (Sequence d X l v).ShortExact),
      cohom d c f h 0 a 1 ≫ boundary d X l t =
        boundary d Y l s ≫ cohom d c f h l b 2) ∧
    IsIso (cohom d c f h l b 2) ∧
    ∃ (tx : Eqv d X l) (ty : Eqv d Y l),
      Normalized d X l e p tx ∧ Normalized d Y l e (f ≫ p) ty ∧
      ∀ z, tx (cohom d c f h l b 2 z) = ty z
end GeoVolumeTwo.Etale.Transfer

namespace Specs.GeoVolumeTwo.EtaTransfer
open _root_.GeoVolumeTwo.Etale.Transfer
def result : Prop := ∀ d : rootsDescent.{u},
  ∃ (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (cl : ∀ X : Scheme.{u}, Torsor (Gm d X) → H1 (Gm d X)),
    (∀ X, Function.Surjective (cl X)) ∧
    (∀ X P L, Bases P L ↔ cl X P = e X (picClass L)) ∧
    (∀ X P {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage (M := Gm d X) V (difference P V s) h ↔ h = cl X P) ∧
    ∀ (c : continuousChange.{u}) {k : Type u} [Field k] [IsAlgClosed k]
      {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
      [ConnectedSpace X], topologicalKrullDim X = 1 →
      ∀ (f : Y ⟶ X) [IsFinite f] [Etale f] [ConnectedSpace Y]
        (l : ℕ), l.Prime → IsUnit (l : k) → Conclusion d c f e p l
end Specs.GeoVolumeTwo.EtaTransfer
