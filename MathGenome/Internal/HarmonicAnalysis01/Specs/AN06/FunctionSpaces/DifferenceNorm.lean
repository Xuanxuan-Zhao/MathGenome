import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Measure

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

noncomputable section

open Specs.AN06.Fourier (Euclidean)

/-- Ordinary complex-valued Lebesgue classes on the native Euclidean space. -/
abbrev EuclideanLp (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (volume : Measure (Euclidean d))

/-- Translation of an equivalence class by the map (x \mapsto x+h). -/
def translateLp {d : ℕ} {p : ℝ≥0∞} (h : Euclidean d) (f : EuclideanLp d p) :
    EuclideanLp d p :=
  Lp.compMeasurePreserving (fun x => x + h) (measurePreserving_add_right volume h) f

/-- The supremum of the (L^p) differences over the closed ball of shifts. -/
def translationModulus {d : ℕ} {p : ℝ≥0∞} (f : EuclideanLp d p) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : Euclidean d) (_ : ‖h‖ ≤ t), ‖translateLp h f - f‖ₑ

/-- The scale measure (dt/t) on the open unit interval. -/
def differenceScaleMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity (fun t => ENNReal.ofReal t⁻¹)

/-- The integrand before taking the (q)-th power. -/
def weightedTranslationModulus {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (f : EuclideanLp d p)
    (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (-s)) * translationModulus f t

/-- The inhomogeneous first-difference expression, including the pointwise supremum at infinity. -/
def continuousDifferenceNorm {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (q : ℝ≥0∞)
    (f : EuclideanLp d p) : ℝ≥0∞ :=
  ‖f‖ₑ + if q = ∞ then
    ⨆ t : Ioo (0 : ℝ) 1, weightedTranslationModulus s f t
  else
    (∫⁻ t, weightedTranslationModulus s f t ^ q.toReal ∂differenceScaleMeasure) ^
      (q.toReal)⁻¹

/-- The radius (2^{-k}) and the corresponding weighted sample. -/
def dyadicRadius (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ k

def dyadicDifferenceSample {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (f : EuclideanLp d p)
    (k : ℕ) : ℝ≥0∞ :=
  weightedTranslationModulus s f (dyadicRadius k)

/-- The inhomogeneous sampled expression, with counting measure on the natural numbers. -/
def dyadicDifferenceNorm {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (q : ℝ≥0∞)
    (f : EuclideanLp d p) : ℝ≥0∞ :=
  ‖f‖ₑ + if q = ∞ then
    ⨆ k : ℕ, dyadicDifferenceSample s f k
  else
    (∑' k : ℕ, dyadicDifferenceSample s f k ^ q.toReal) ^ (q.toReal)⁻¹

def translateLpAeType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (h : Euclidean d) (f : EuclideanLp d p),
    translateLp h f =ᵐ[volume] fun x => f (x + h)

def translationModulusMonotoneType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (f : EuclideanLp d p), Monotone (translationModulus f)

def weightedTranslationModulusMeasurableType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (f : EuclideanLp d p),
    Measurable (weightedTranslationModulus s f)

def translationModulusLeType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : EuclideanLp d p) (t : ℝ),
    translationModulus f t ≤ 2 * ‖f‖ₑ

def dyadicDifferenceSampleEqType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (s : ℝ) (f : EuclideanLp d p) (k : ℕ),
    dyadicDifferenceSample s f k =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * translationModulus f (dyadicRadius k)

def continuousDyadicDifferenceNormType : Prop :=
  ∀ (s : ℝ) (q : ℝ≥0∞), 0 < s → s < 1 → 1 ≤ q →
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞}, 1 ≤ p → ∀ f : EuclideanLp d p,
        continuousDifferenceNorm s q f ≤ C * dyadicDifferenceNorm s q f ∧
        dyadicDifferenceNorm s q f ≤ C * continuousDifferenceNorm s q f

def EuclideanLpType : Type 1 := ℕ → ℝ≥0∞ → Type
def translateLpType : Type := ∀ {d : ℕ} {p : ℝ≥0∞}, Euclidean d → EuclideanLp d p → EuclideanLp d p
def translationModulusType : Type := ∀ {d : ℕ} {p : ℝ≥0∞}, EuclideanLp d p → ℝ → ℝ≥0∞
def differenceScaleMeasureType : Type := Measure ℝ
def weightedTranslationModulusType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℝ → EuclideanLp d p → ℝ → ℝ≥0∞
def continuousDifferenceNormType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℝ → ℝ≥0∞ → EuclideanLp d p → ℝ≥0∞
def dyadicRadiusType : Type := ℕ → ℝ
def dyadicDifferenceSampleType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℝ → EuclideanLp d p → ℕ → ℝ≥0∞
def dyadicDifferenceNormType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℝ → ℝ≥0∞ → EuclideanLp d p → ℝ≥0∞

end

end Specs.AN06.FunctionSpaces
