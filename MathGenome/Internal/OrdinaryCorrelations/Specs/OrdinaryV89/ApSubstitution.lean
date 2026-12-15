import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Specs.OrdinaryV89

/-- The Jacobian formula on a Borel set for a specified derivative within that set. -/
def jacobianSubstitutionStatement : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsAddHaarMeasure μ]
    {E : Set X} {F : X → X} {D : X → X →L[ℝ] X},
    MeasurableSet E → (∀ x ∈ E, HasFDerivWithinAt F (D x) E x) → InjOn F E →
      MeasurableSet (F '' E) ∧
      (∀ g : X → ℝ≥0∞, (∫⁻ y in F '' E, g y ∂μ) =
        ∫⁻ x in E, ENNReal.ofReal |(D x).det| * g (F x) ∂μ) ∧
      (∀ g : X → ℝ, (IntegrableOn g (F '' E) μ ↔
        IntegrableOn (fun x => |(D x).det| * g (F x)) E μ) ∧
        (∫ y in F '' E, g y ∂μ) = ∫ x in E, |(D x).det| * g (F x) ∂μ)

/-- In particular, the formula uses the ambient derivative on any Borel subset of an
open domain of an injective C¹ map. This includes injective C¹ local diffeomorphisms. -/
def openSubstitutionStatement : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsAddHaarMeasure μ]
    {U E : Set X} {F : X → X},
    IsOpen U → ContDiffOn ℝ 1 F U → InjOn F U → MeasurableSet E → E ⊆ U →
      MeasurableSet (F '' E) ∧
      (∀ g : X → ℝ≥0∞, (∫⁻ y in F '' E, g y ∂μ) =
        ∫⁻ x in E, ENNReal.ofReal |(fderiv ℝ F x).det| * g (F x) ∂μ) ∧
      (∀ g : X → ℝ, (IntegrableOn g (F '' E) μ ↔
        IntegrableOn (fun x => |(fderiv ℝ F x).det| * g (F x)) E μ) ∧
        (∫ y in F '' E, g y ∂μ) = ∫ x in E, |(fderiv ℝ F x).det| * g (F x) ∂μ)

/-- Real substitution on Borel subsets of the monotonicity domain, including image
length as an extended nonnegative integral. The derivative can vanish. -/
def monotoneSubstitutionStatement : Prop :=
  ∀ {I E : Set ℝ} {F D : ℝ → ℝ},
    (StrictMonoOn F I ∨ StrictAntiOn F I) → (∀ x ∈ I, HasDerivWithinAt F (D x) I x) →
    MeasurableSet E → E ⊆ I →
      MeasurableSet (F '' E) ∧
      (volume (F '' E) = ∫⁻ x in E, ENNReal.ofReal |D x|) ∧
      (∀ g : ℝ → ℝ≥0∞, (∫⁻ y in F '' E, g y) =
        ∫⁻ x in E, ENNReal.ofReal |D x| * g (F x)) ∧
      (∀ g : ℝ → ℝ, (IntegrableOn g (F '' E) ↔
        IntegrableOn (fun x => |D x| * g (F x)) E) ∧
        (∫ y in F '' E, g y) = ∫ x in E, |D x| * g (F x))

/-- For a compact interval the image length is finite and the absolute derivative
has a real integral equal to that length. -/
def intervalImageLengthStatement : Prop :=
  ∀ {a b : ℝ} {F D : ℝ → ℝ},
    (StrictMonoOn F (uIcc a b) ∨ StrictAntiOn F (uIcc a b)) →
    (∀ x ∈ uIcc a b, HasDerivWithinAt F (D x) (uIcc a b) x) →
    IntegrableOn (fun x => |D x|) (uIcc a b) ∧
      volume.real (F '' uIcc a b) = (∫ x in uIcc a b, |D x|)

/-- For a map that changes only coordinate i on an open convex neighbourhood,
the determinant is the signed partial derivative in that coordinate. If that
partial derivative is nonzero, the absolute partial derivative is the weight
in both substitution formulas, on every Borel subset of the neighbourhood. -/
def oneCoordinateSubstitutionStatement : Prop :=
  ∀ {d : ℕ} (i : Fin d) {U E : Set (Fin d → ℝ)} {F : (Fin d → ℝ) → Fin d → ℝ},
    IsOpen U → Convex ℝ U → ContDiffOn ℝ 1 F U →
    (∀ x ∈ U, ∀ j ≠ i, F x j = x j) →
    (∀ x ∈ U, fderiv ℝ F x (Pi.single i 1) i ≠ 0) →
    MeasurableSet E → E ⊆ U →
      (∀ x ∈ U, (fderiv ℝ F x).det = fderiv ℝ F x (Pi.single i 1) i) ∧
      MeasurableSet (F '' E) ∧
      (∀ g : (Fin d → ℝ) → ℝ≥0∞, (∫⁻ y in F '' E, g y) =
        ∫⁻ x in E, ENNReal.ofReal |fderiv ℝ F x (Pi.single i 1) i| * g (F x)) ∧
      (∀ g : (Fin d → ℝ) → ℝ, (IntegrableOn g (F '' E) ↔
        IntegrableOn (fun x => |fderiv ℝ F x (Pi.single i 1) i| * g (F x)) E) ∧
        (∫ y in F '' E, g y) = ∫ x in E, |fderiv ℝ F x (Pi.single i 1) i| * g (F x))

end Specs.OrdinaryV89
