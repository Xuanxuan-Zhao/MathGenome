import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DivFamilies
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FibreEquation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Hilb GeoVolumeTwo.Divisor
open SchemeFoundations.LineBundleSpecs (unit)
universe u
namespace Specs.GeoVolumeTwo.MODA03

def fieldCurve : Prop :=
  ∀ {k : Type u} [Field k] {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)),
    IsCurve p → Smooth p → IsProper p → SmoothOfRelativeDimension 1 p

def projectiveLine : Prop :=
  ∀ (S : Scheme.{u}), let p := (projectiveSpace S 1).hom
    IsProper p ∧ SmoothOfRelativeDimension 1 p

def closedPoints : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B), SmoothOfRelativeDimension 1 X.hom →
    ∀ (T : Over B) (t : T.left),
    let F := (proj X T).fiber t
    ∀ x : F, IsClosed ({x} : Set F) → ∃ _ : IsDomain (F.presheaf.stalk x), IsDiscreteValuationRing (F.presheaf.stalk x)

def equation : Prop :=
  ∀ {k : Type u} [CommRing k] [IsNoetherianRing k] (X : SchemeOverRing k),
    SmoothOfRelativeDimension 1 X.hom → ∀ (T : SchemeOverRing k) (x : space X T),
    let p := proj X T
    let A := T.left.presheaf.stalk (p x)
    let C := (space X T).presheaf.stalk x
    letI := (p.stalkMap x).hom.toAlgebra
    ∀ f : C, IsSMulRegular (C ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A C)) f →
      FibreEquation.conclusion A f

def chartPresentation : Prop :=
  ∀ (Y : Scheme.{u}) (U : Y.affineOpens) (f : Γ(Y, U.1)),
    Algebra.FinitePresentation Γ(Y, U.1) (Γ(Y, U.1) ⧸ Ideal.span {f})

def finiteFreeIff : Prop :=
  ∀ {k : Type u} [CommRing k] [IsNoetherianRing k] (X : SchemeOverRing k),
    SmoothOfRelativeDimension 1 X.hom → IsProper X.hom →
    ∀ (T : SchemeOverRing k) (I : (space X T).IdealSheafData),
    let p := I.subschemeι ≫ proj X T
    Relative X I ↔ IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p

def pullbackRank : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {T U : Over B} (I : (space X T).IdealSheafData),
    let p := I.subschemeι ≫ proj X T
    IsFinite p → Flat p → LocallyOfFinitePresentation p →
    ∀ f : U ⟶ T, let q := (inverse X f I).subschemeι ≫ proj X U
      IsFinite q ∧ Flat q ∧ LocallyOfFinitePresentation q ∧ ∀ u, q.finrank u = p.finrank (f.left u)

def fibreDegree : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {T : Over B} (I : (space X T).IdealSheafData),
    let p := I.subschemeι ≫ proj X T
    IsFinite p → Flat p → LocallyOfFinitePresentation p →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B)
      (f : Over.mk b ⟶ T) (x : Spec (.of K)),
    let J := inverse X f I
    cohomologyDimension (k := K) (J.subschemeι ≫ proj X (Over.mk b))
      (unit J.subscheme) 0 = p.finrank (f.left x)

end Specs.GeoVolumeTwo.MODA03
