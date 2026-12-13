import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLowEdge
open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.FiniteSite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.Etale.RelativePull
variable {c : continuousChange.{u}} (P : Pull AddCommGrpCat.{u} c) (s : Derived.System AddCommGrpCat.{u} c)
  {S X Y Z : Scheme.{u}}

def globalContinuity {d : continuousChange.{u}} (P : Pull AddCommGrpCat.{u} d) : Prop :=
  ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ (B : FiniteSite.System D AddCommGrpCat.{u} d)
    (G : AbSheaf c.pt) (l : Legs B c G), ColimitSheaf B c l → ∀ n, global P B c l n

def classTransition (P : Pull AddCommGrpCat.{u} c) (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) (n : ℕ) :
    (relative AddCommGrpCat.{u} f n).obj F ⟶ (relative AddCommGrpCat.{u} k n).obj G :=
  Functor.whiskerLeft (change f).op (P.map φ n) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (NatTrans.op (MorphismProperty.Over.pullbackComp
      (P := @AlgebraicGeometry.Etale) (Q := ⊤) r f k h).hom) ((classes AddCommGrpCat.{u} Y n).obj G)

def derivedLeg (s : Derived.System AddCommGrpCat.{u} c) (r : Y ⟶ X) {F : AbSheaf X} {G : AbSheaf Y}
    (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) : Low.one F ⟶ (push AddCommGrpCat.{u} c r).obj (Low.one G) :=
  (singleFunctor _ 0).map φ ≫ Low.row s r G

def derivedTransition (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
    {F : AbSheaf X} {G : AbSheaf Y} (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) (n : ℕ) :
    (Rq (A := AddCommGrpCat.{u}) c f n).obj F ⟶ (Rq (A := AddCommGrpCat.{u}) c k n).obj G :=
  (homologyFunctor (Sh S AddCommGrpCat.{u}) n).map ((push AddCommGrpCat.{u} c f).map (derivedLeg s r φ) ≫
    (s.comp r f k h).hom.app (Low.one G))

end GeoVolumeTwo.Etale.RelativePull

namespace Specs.GeoVolumeTwo.EtaRelativePull
open _root_.GeoVolumeTwo.Etale.RelativePull
def result : Prop :=
  ∀ (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c),
  (∃ (P : Pull AddCommGrpCat.{u} c) (e : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ),
    relative AddCommGrpCat.{u} f n ⋙ presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u} ≅ Rq (A := AddCommGrpCat.{u}) c f n),
    globalContinuity P ∧
    ∀ {S X Y : Scheme.{u}} (f : X ⟶ S) (r : Y ⟶ X) (k : Y ⟶ S) (h : k = r ≫ f)
      {F : AbSheaf X} {G : AbSheaf Y} (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) (n : ℕ),
      (presheafToSheaf S.smallEtaleTopology AddCommGrpCat.{u}).map (classTransition P f r k h φ n) ≫
        (e k n).hom.app G = (e f n).hom.app F ≫ derivedTransition s f r k h φ n) ∧
  ∀ {X Y Z : Scheme.{u}} (r : Y ⟶ X) (t : Z ⟶ Y) (l : Z ⟶ X) (h : l = t ≫ r)
    {F : AbSheaf X} {G : AbSheaf Y} {H : AbSheaf Z}
    (φ : F ⟶ (direct AddCommGrpCat.{u} c r).obj G) (ψ : G ⟶ (direct AddCommGrpCat.{u} c t).obj H),
    derivedLeg s l (φ ≫ (direct AddCommGrpCat.{u} c r).map ψ ≫ (directComp AddCommGrpCat.{u} c t r l h).hom.app H) =
      derivedLeg s r φ ≫ (push AddCommGrpCat.{u} c r).map (derivedLeg s t ψ) ≫
        (s.comp t r l h).hom.app (Low.one H)
end Specs.GeoVolumeTwo.EtaRelativePull
