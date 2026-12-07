import Mathlib.AlgebraicGeometry.Morphisms.Etale
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothJacobianCharts

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations.EtaleMorphisms

universe u v

def etaleIffSmoothOfRelativeDimensionZeroType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), Etale f ↔ SmoothOfRelativeDimension 0 f

def etaleIffFlatFormallyUnramifiedType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    Etale f ↔ Flat f ∧ FormallyUnramified f ∧ LocallyOfFinitePresentation f

/-- Uniqueness in a square-zero lifting square is equality of any two lifts. -/
def formallyUnramifiedIffSquareZeroUniquenessType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), LocallyOfFinitePresentation f →
    (FormallyUnramified f ↔
      ∀ {T₀ T : Scheme.{u}} (i : T₀ ⟶ T), Specs.SchemeFoundations.squareZeroThickeningValue i →
        ∀ a b : T ⟶ X, i ≫ a = i ≫ b → a ≫ f = b ≫ f → a = b)

/-- On a nonempty chart the relative dimension is the number of variables outside the minor. -/
def standardSmoothChartDimensionType : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Nontrivial B]
    {n r d : ℕ} (_ : Algebra.SubmersivePresentation A B (Fin n) (Fin r)),
    Algebra.IsStandardSmoothOfRelativeDimension d A B ↔ d = n - r

/-- The zero algebra gives an empty chart and has a presentation of relative dimension zero. -/
def emptyStandardSmoothChartType : Prop :=
  ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Subsingleton B],
    Algebra.IsStandardSmoothOfRelativeDimension 0 A B

/-- Geometric interpretation of relative dimension zero for a smooth morphism.
The infimum defining dimension uses open neighbourhoods inside the scheme fibre. -/
def etaleIffSmoothZeroDimensionalFibersType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    Etale f ↔ Smooth f ∧ ∀ (s : S) (x : f.fiber s),
      Specs.SchemeFoundations.SchemeDimensionAtPoint.dimensionAtValue (f.fiber s) x = 0

end Specs.SchemeFoundations.EtaleMorphisms
