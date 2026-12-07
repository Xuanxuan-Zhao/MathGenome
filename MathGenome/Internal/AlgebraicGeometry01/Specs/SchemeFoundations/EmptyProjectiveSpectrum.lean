import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The empty projective spectrum criterion of GEO-01, Lemma 6.9. -/

noncomputable section

namespace Specs.SchemeFoundations.EmptyProjectiveSpectrum

open AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

abbrev PolynomialGrade (A : Type u) [CommRing A] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A

variable {A : Type u} [CommRing A] {n : ℕ}

/-- Each descended component is the image of the corresponding polynomial component
under the actual quotient map. It is naturally an `A`-submodule. -/
def quotientGrade (I : HomogeneousIdeal (PolynomialGrade A n)) (r : ℕ) :
    Submodule A (MvPolynomial (Fin (n + 1)) A ⧸ I.toIdeal) :=
  (PolynomialGrade A n r).map (Ideal.Quotient.mkₐ A I.toIdeal).toLinearMap

/-- The image components give the quotient a direct sum grading. -/
def QuotientGraded : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (I : HomogeneousIdeal (PolynomialGrade A n)),
    Nonempty (GradedRing (quotientGrade I))

/-- The images of the degree-one variables give a standard open cover. -/
def StandardCharts : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (I : HomogeneousIdeal (PolynomialGrade A n))
    [GradedRing (quotientGrade I)],
    (⨆ i : Fin (n + 1), Proj.basicOpen (quotientGrade I)
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i))) = ⊤

/-- A standard chart is empty precisely when its degree-zero localization is the zero
ring, which holds precisely when the variable image is nilpotent. -/
def StandardChartEmpty : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (I : HomogeneousIdeal (PolynomialGrade A n))
    [GradedRing (quotientGrade I)] (i : Fin (n + 1)),
    let x := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)
    (IsEmpty (Proj.basicOpen (quotientGrade I) x) ↔
      Subsingleton (HomogeneousLocalization.Away (quotientGrade I) x)) ∧
    (Subsingleton (HomogeneousLocalization.Away (quotientGrade I) x) ↔ IsNilpotent x)

/-- Emptiness of the scheme, vanishing in a positive degree, and eventual vanishing
of the actual quotient components are equivalent. -/
def EmptyIffVanishing : Prop :=
  ∀ {A : Type u} [CommRing A] {n : ℕ} (I : HomogeneousIdeal (PolynomialGrade A n))
    [GradedRing (quotientGrade I)],
    (IsEmpty (Proj (quotientGrade I)) ↔ ∃ N > 0, quotientGrade I N = ⊥) ∧
    ((∃ N > 0, quotientGrade I N = ⊥) ↔
      ∃ N : ℕ, ∀ r ≥ N, quotientGrade I r = ⊥)

end Specs.SchemeFoundations.EmptyProjectiveSpectrum
