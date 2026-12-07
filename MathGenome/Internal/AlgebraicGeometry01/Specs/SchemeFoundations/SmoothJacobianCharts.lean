import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory

universe u v w

namespace Specs.SchemeFoundations

def squareZeroThickeningType : Type (u + 1) :=
  ∀ {T₀ T : Scheme.{u}}, (T₀ ⟶ T) → Prop

/-- The defining ideal sheaf of the closed immersion has square zero. -/
def squareZeroThickeningValue : squareZeroThickeningType.{u} :=
  fun i => IsClosedImmersion i ∧ i.ker ^ 2 = ⊥

def formallySmoothMorphismType : Type (u + 1) :=
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop

/-- A lift through a square-zero closed thickening exists near each point of the test scheme. -/
def formallySmoothMorphismValue : formallySmoothMorphismType.{u} :=
  fun {X S} f =>
    ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T) (_ : squareZeroThickeningValue i)
      (a : T₀ ⟶ X) (b : T ⟶ S), a ≫ f = i ≫ b →
        ∀ t : T, ∃ (W : T.Opens) (_ : t ∈ W) (l : W.toScheme ⟶ X),
          i.resLE W (i ⁻¹ᵁ W) le_rfl ≫ l = (i ⁻¹ᵁ W).ι ≫ a ∧
          l ≫ f = W.ι ≫ b

set_option linter.checkUnivs false in
def unitJacobianMinorType : Type (max (u + 1) (v + 1)) :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop

/-- A polynomial quotient presentation with a unit minor using every defining relation.
Principal localizations are allowed by including an inverse variable and its relation. -/
def unitJacobianMinorValue : unitJacobianMinorType.{u, v} :=
  fun {A B} _ _ f =>
    letI := f.toAlgebra
    ∃ (n r : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin r)) (j : Fin r ↪ Fin n),
      IsUnit (Matrix.det fun a b : Fin r =>
        MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a)))

def unitJacobianMinorIffStandardSmooth : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B),
    unitJacobianMinorValue f ↔ f.IsStandardSmooth

def unitJacobianMinorOfLocalizationAway : Prop :=
  ∀ {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (c : B) [IsLocalization.Away c C] (n r : ℕ)
    (P : Algebra.Presentation A B (Fin n) (Fin r)) (j : Fin r ↪ Fin n),
      IsUnit (algebraMap B C (Matrix.det fun a b : Fin r =>
        MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a)))) →
      unitJacobianMinorValue (algebraMap A C)

def emptyRelationJacobianMinor : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin 0)) (j : Fin 0 ↪ Fin n),
      (Matrix.det fun a b : Fin 0 =>
        MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a))) = 1

def smoothIffUnitJacobianCharts : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    Smooth f ↔
      ∀ x : X, ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        unitJacobianMinorValue (f.appLE V U e).hom

def smoothIffFormallySmooth : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    LocallyOfFinitePresentation f → (Smooth f ↔ formallySmoothMorphismValue f)

end Specs.SchemeFoundations
