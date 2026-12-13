import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Elliptic
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
universe u
noncomputable section

namespace GeoVolumeTwo.ShortCubicImage
variable {B : Scheme.{u}} (C : StandardCharts B 2)
    (a b : Γ(B, ⊤)) {W : Over B} (q : W ⟶ projectiveSpace B 2)

def OnEquation : Prop :=
  ∀ j : Fin 3,
    let D := q.left ⁻¹ᵁ C.opens j
    let c := fun k => q.left.app (C.opens j) (C.coord j k)
    let f := W.hom.appLE ⊤ D (by simp)
    equation (f a) (f b) (c 0) (c 1) (c 2)

def index (z : Bool) : Fin 3 := if z then 2 else 1
abbrev domain (z : Bool) := q.left ⁻¹ᵁ C.opens (index z)
abbrev scalar (z : Bool) := (W.hom.appLE ⊤ (domain C q z) (by simp)).hom
abbrev coord (z : Bool) (k : Fin 3) := q.left.app (C.opens (index z)) (C.coord (index z) k)
abbrev pair (z : Bool) : ULift.{u} Bool → Γ(W.left, domain C q z) :=
  fun k => if k.down then coord C q z 0 else coord C q z (index (!z))

def Transfer : Prop :=
  ∀ (z : Bool) (P : MvPolynomial (ULift.{u} Bool) Γ(B, ⊤)),
    MvPolynomial.eval₂Hom (scalar C q z) (pair C q z) P = 0 →
    ∀ (T : Type u) [CommRing T] (h : Γ(B, ⊤) →+* T) (x t : T),
      (if z then equation (h a) (h b) x t 1 else equation (h a) (h b) x 1 t) →
      MvPolynomial.eval₂Hom h (fun k => if k.down then x else t) P = 0

def ChartConclusion : Prop :=
  (scalar C q true).Smooth ∧
  ∀ (T : Type u) [CommRing T] (h : Γ(B, ⊤) →+* T) (x t : T),
    equation (h a) (h b) x t 1 →
    ∃ φ : Γ(W.left, domain C q true) →+* T, φ.comp (scalar C q true) = h ∧
      φ (coord C q true 0) = x ∧ φ (coord C q true 1) = t

end GeoVolumeTwo.ShortCubicImage

open GeoVolumeTwo GeoVolumeTwo.ShortCubicImage in
def Specs.GeoVolumeTwo.ShortCubicImage.imageStatement : Prop :=
  ∀ {B : Scheme.{u}} [IsAffine B] (F : Family B) (C : StandardCharts B 2)
    (i : Over.mk F.π ⟶ projectiveSpace B 2) [IsClosedImmersion i.left]
    (a b : Γ(B, ⊤)), OnEquation C a b i → Transfer C a b i →
    (∀ {W : Over B} (q : W ⟶ projectiveSpace B 2),
      OnEquation C a b q ↔ ∃! l : W ⟶ Over.mk F.π, l ≫ i = q) ∧
    ChartConclusion C a b i
