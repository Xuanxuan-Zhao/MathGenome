import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.EtaleMorphisms

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations.SmoothEtaleLoci

universe u v

def locusType : Type (u + 1) :=
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → X.Opens

/-- The largest open of the source on which the morphism is smooth. -/
def smoothLocusValue : locusType.{u} :=
  fun {X _} f => ⨆ U : {U : X.Opens // Smooth (U.ι ≫ f)}, U.val

/-- The largest open of the source on which the morphism is étale. -/
def etaleLocusValue : locusType.{u} :=
  fun {X _} f => ⨆ U : {U : X.Opens // Etale (U.ι ≫ f)}, U.val

def memSmoothLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    x ∈ smoothLocusValue f ↔ ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f)

def memEtaleLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    x ∈ etaleLocusValue f ↔ ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)

def smoothOnSmoothLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Smooth ((smoothLocusValue f).ι ≫ f)

def etaleOnEtaleLocusType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Etale ((etaleLocusValue f).ι ≫ f)

def smoothLocusEqType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f],
    smoothLocusValue f = f.smoothLocus

/-- A finite polynomial quotient with as many equations as variables and unit full Jacobian. -/
def squareJacobian {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  letI := f.toAlgebra
  ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin n)),
    IsUnit (Matrix.det fun a b : Fin n =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv b (P.relation a)))

def squareJacobianIffStandardSmoothZeroType : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B),
    squareJacobian f ↔ f.IsStandardSmoothOfRelativeDimension 0

def memSmoothLocusIffJacobianChartType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    x ∈ smoothLocusValue f ↔
      ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        unitJacobianMinorValue (f.appLE V U e).hom

def memEtaleLocusIffSquareJacobianChartType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    x ∈ etaleLocusValue f ↔
      ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        squareJacobian (f.appLE V U e).hom

def smoothBaseChangeType : Prop :=
  ∀ {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : X' ⟶ X} {f' : X' ⟶ T},
    IsPullback p f' f g → Smooth f → Smooth f'

def etaleBaseChangeType : Prop :=
  ∀ {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : X' ⟶ X} {f' : X' ⟶ T},
    IsPullback p f' f g → Etale f → Etale f'

def preimageSmoothLocusLeType : Prop :=
  ∀ {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : X' ⟶ X} {f' : X' ⟶ T},
    IsPullback p f' f g → p ⁻¹ᵁ smoothLocusValue f ≤ smoothLocusValue f'

def preimageEtaleLocusLeType : Prop :=
  ∀ {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : X' ⟶ X} {f' : X' ⟶ T},
    IsPullback p f' f g → p ⁻¹ᵁ etaleLocusValue f ≤ etaleLocusValue f'

end Specs.SchemeFoundations.SmoothEtaleLoci
