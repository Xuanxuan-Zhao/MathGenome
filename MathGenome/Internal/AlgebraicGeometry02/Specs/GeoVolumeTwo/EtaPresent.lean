import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZMT
import Mathlib.CategoryTheory.Presentable.Finite

open CategoryTheory Limits AlgebraicGeometry Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.Presentation
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]

structure Family (X : Scheme.{u}) where
  n : ℕ
  obj : Fin n → X.Etale
  affine : ∀ i, IsAffine (obj i).left
  good : ∀ i, qcqs X (obj i)

structure Data (F : ModSheaf X R) where
  rel : Family X
  gen : Family X
  source : Cofan (fun i => free R (rel.obj i))
  target : Cofan (fun i => free R (gen.obj i))
  sourceColimit : IsColimit source
  targetColimit : IsColimit target
  matrix : source.pt ⟶ target.pt
  quotient : target.pt ⟶ F
  zero : matrix ≫ quotient = 0
  universal : IsColimit (CokernelCofork.ofπ quotient zero)

def Presented (F : ModSheaf X R) : Prop := Nonempty (Data F)

abbrev pull (R : Type u) [CommRing R] (p : Y ⟶ X) := inverseImage (ModuleCat.{u} R) p

def Matches (p : Y ⟶ X) (U : Family X) (V : Family Y) : Prop :=
  ∃ e : Fin U.n ≃ Fin V.n, ∀ i, Nonempty ((change p).obj (U.obj i) ≅ V.obj (e i))

def Descends (p : Y ⟶ X) {F : ModSheaf Y R} (B : Data F) : Prop :=
  ∃ (G : ModSheaf X R) (A : Data G),
    Matches p A.rel B.rel ∧ Matches p A.gen B.gen ∧
    ∃ (r : (pull R p).obj (A.source.pt) ≅ B.source.pt)
      (g : (pull R p).obj (A.target.pt) ≅ B.target.pt)
      (e : (pull R p).obj G ≅ F),
      (pull R p).map A.matrix ≫ g.hom = r.hom ≫ B.matrix ∧
      (pull R p).map A.quotient ≫ e.hom = g.hom ≫ B.quotient

def Descent {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (c : Cone D)
    (R : Type u) [CommRing R] : Prop :=
  (∀ (F : ModSheaf c.pt R) (B : Data F), ∃ i, Descends (c.π.app i) B) ∧
  ∀ (i : I) (F G : ModSheaf (D.obj i) R), Presented F → Presented G →
    (∀ (d : continuousChange.{u}) (adj : Adjoints (ModuleCat.{u} R) d)
      (f : (pull R (c.π.app i)).obj F ⟶ (pull R (c.π.app i)).obj G),
      ∃ (j : I) (a : j ⟶ i) (g : (pull R (D.map a)).obj F ⟶ (pull R (D.map a)).obj G),
        let e := inverseComp (c := d) adj _ _ _ (c.w a).symm
        f ≫ e.hom.app G = e.hom.app F ≫ (pull R (c.π.app j)).map g) ∧
    ∀ (f g : F ⟶ G), (pull R (c.π.app i)).map f = (pull R (c.π.app i)).map g →
      ∃ (j : I) (a : j ⟶ i), (pull R (D.map a)).map f = (pull R (D.map a)).map g

/-- Identity gives the affine case. Product with a fixed qc separated scheme
includes the projective line over the integers with both charts. -/
def BaseFamily (T : Scheme.{u} ⥤ Scheme.{u}) : Prop :=
  T = 𝟭 _ ∨ ∃ X : Scheme.{u}, CompactSpace X ∧ X.IsSeparated ∧ T = prod.functor.obj X
end GeoVolumeTwo.Presentation

namespace Specs.GeoVolumeTwo.EtaPresent
open _root_.GeoVolumeTwo.Presentation
set_option maxHeartbeats 1000000
def compact : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (R : Type u) [CommRing R]
    (F : ModSheaf X R), Presented F → IsFinitelyPresentable.{u} F

def generation : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (R : Type u) [CommRing R]
    (F : ModSheaf X R), ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ ModSheaf X R) (c : Cocone D), (∀ j, Presented (D.obj j)) ∧
        Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F)

def descent : Prop :=
  ∀ (T : Scheme.{u} ⥤ Scheme.{u}), BaseFamily T →
    ∀ {J : Type u} [SmallCategory J] [IsFiltered J] (A : J ⥤ CommRingCat.{u})
      (a : Cocone A), IsColimit a → ∀ (R : Type u) [CommRing R],
      Descent (T.mapCone (Scheme.Spec.mapCone a.op)) R

def models : Prop :=
  ∀ (T : Scheme.{u} ⥤ Scheme.{u}), BaseFamily T →
    ∀ (A : CommRingCat.{u}) (R : Type u) [CommRing R]
      (F : ModSheaf (T.obj (Spec A)) R) (B : Data F),
      ∃ (A₀ : CommRingCat.{u}) (f : A₀ ⟶ A), Algebra.FiniteType ℤ A₀ ∧
        Function.Injective f.hom ∧ Descends (T.map (Spec.map f)) B

def constructibility : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X] [X.IsSeparated] (R : Type u) [CommRing R] [Finite R]
    (F : ModSheaf X R), Presented F → constructibleMod F
end Specs.GeoVolumeTwo.EtaPresent
