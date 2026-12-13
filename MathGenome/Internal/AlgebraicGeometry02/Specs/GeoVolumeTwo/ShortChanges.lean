import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u
noncomputable section
namespace GeoVolumeTwo.ShortChanges
variable {T : Over base.{u}} {p q r : T ⟶ U}
  {C D E : StandardCharts T.left 2}

abbrev Pointed (X : PointedCubic p C) (Y : PointedCubic q D) :=
  {e : X.curve ≅ Y.curve // X.origin ≫ e.hom = Y.origin}

def AffinePoint (X : PointedCubic p C) {W : Over T.left} (f : W ⟶ X.curve)
    (x y : Γ(W.left,⊤)) : Prop :=
  let g := (f ≫ X.inclusion).left
  ∃ h : ⊤ ≤ g ⁻¹ᵁ C.opens 2,
    g.appLE (C.opens 2) ⊤ h (C.coord 2 0) = x ∧
    g.appLE (C.opens 2) ⊤ h (C.coord 2 1) = y

def Carries (p q : T ⟶ U) (v : Γ(T.left,⊤)ˣ) : Prop :=
  q = act ((gmEquiv T).symm v) p

def Scales (X : PointedCubic p C) (Y : PointedCubic q D)
    (e : X.curve ≅ Y.curve) (v : Γ(T.left,⊤)ˣ) : Prop :=
  ∀ {W : Over T.left} (f : W ⟶ X.curve) (x y : Γ(W.left,⊤)),
    AffinePoint X f x y →
    AffinePoint Y (f ≫ e.hom) (W.hom.appTop v.val ^ 2 * x) (W.hom.appTop v.val ^ 3 * y)

end GeoVolumeTwo.ShortChanges

open GeoVolumeTwo.ShortChanges
namespace Specs.GeoVolumeTwo.ShortChanges
variable {T : Over base.{u}} {p q r : T ⟶ U} {C D E : StandardCharts T.left 2}

def classification : Prop :=
  ∀ {T : Over base.{u}} {p q : T ⟶ U} {C D : StandardCharts T.left 2}
    (X : PointedCubic p C) (Y : PointedCubic q D),
    (∀ e : Pointed X Y, ∃! v : Γ(T.left,⊤)ˣ, Carries p q v ∧ Scales X Y e.val v) ∧
    (∀ v : Γ(T.left,⊤)ˣ, Carries p q v → ∃! e : Pointed X Y, Scales X Y e.val v)

def composition : Prop :=
  ∀ {T : Over base.{u}} {p q r : T ⟶ U} {C D E : StandardCharts T.left 2}
    (X : PointedCubic p C) (Y : PointedCubic q D) (Z : PointedCubic r E)
    (e : Pointed X Y) (f : Pointed Y Z) (v w : Γ(T.left,⊤)ˣ),
    Carries p q v → Scales X Y e.val v → Carries q r w → Scales Y Z f.val w →
    Carries p r (w*v) ∧ Scales X Z (e.val.trans f.val) (w*v)

def inversion : Prop :=
  ∀ {T : Over base.{u}} {p : T ⟶ U} {C : StandardCharts T.left 2}
    (X : PointedCubic p C), Carries p p (-1) ∧
    ∃ e : Pointed X X, e.val.hom ≫ e.val.hom = 𝟙 _ ∧ Scales X X e.val (-1) ∧
      ∀ {W : Over T.left} (f : W ⟶ X.curve) (x y : Γ(W.left,⊤)),
        AffinePoint X f x y → AffinePoint X (f ≫ e.val.hom) x (-y)

end Specs.GeoVolumeTwo.ShortChanges
