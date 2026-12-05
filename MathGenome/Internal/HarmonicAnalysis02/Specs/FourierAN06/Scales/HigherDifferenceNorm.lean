import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal

namespace Specs.FourierAN06.Scales.HigherDifference

noncomputable section

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Complex-valued Lebesgue equivalence classes on Euclidean space. -/
abbrev EuclideanLp (d : ℕ) (p : ℝ≥0∞) : Type :=
  Lp ℂ p (volume : Measure (Euclidean d))

variable {d : ℕ} {p : ℝ≥0∞}

def translate (h : Euclidean d) : Module.End ℂ (EuclideanLp d p) :=
  Lp.compMeasurePreservingₗ ℂ (fun x => x + h) (measurePreserving_add_right volume h)

/-- The (m)-th power of the translation minus the identity. -/
def difference (m : ℕ) (h : Euclidean d) : Module.End ℂ (EuclideanLp d p) :=
  (translate h - 1) ^ m

def modulus (m : ℕ) (f : EuclideanLp d p) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : Euclidean d) (_ : ‖h‖ ≤ t), ‖difference m h f‖ₑ

/-- The measure (dt/t) on the open unit interval. -/
def scaleMeasure : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity (fun t => ENNReal.ofReal t⁻¹)

def weightedModulus (m : ℕ) (s : ℝ) (f : EuclideanLp d p) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ (-s)) * modulus m f t

/-- The inhomogeneous difference expression, with the essential supremum at (q=infty). -/
def continuousNorm (m : ℕ) (s : ℝ) (q : ℝ≥0∞) (f : EuclideanLp d p) : ℝ≥0∞ :=
  ‖f‖ₑ + eLpNorm (weightedModulus m s f) q scaleMeasure

def dyadicRadius (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k

def dyadicSample (m : ℕ) (s : ℝ) (f : EuclideanLp d p) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * modulus m f (dyadicRadius k)

def dyadicNorm (m : ℕ) (s : ℝ) (q : ℝ≥0∞) (f : EuclideanLp d p) : ℝ≥0∞ :=
  ‖f‖ₑ + eLpNorm (dyadicSample m s f) q Measure.count

def euclideanLpType : Type 1 := ℕ → ℝ≥0∞ → Type
def translateType : Type := ∀ {d : ℕ} {p : ℝ≥0∞}, Euclidean d →
  Module.End ℂ (EuclideanLp d p)
def differenceType : Type := ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → Euclidean d →
  Module.End ℂ (EuclideanLp d p)
def modulusType : Type := ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → EuclideanLp d p → ℝ → ℝ≥0∞
def scaleMeasureType : Type := Measure ℝ
def weightedModulusType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → ℝ → EuclideanLp d p → ℝ → ℝ≥0∞
def continuousNormType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → ℝ → ℝ≥0∞ → EuclideanLp d p → ℝ≥0∞
def dyadicRadiusType : Type := ℕ → ℝ
def dyadicSampleType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → ℝ → EuclideanLp d p → ℕ → ℝ≥0∞
def dyadicNormType : Type :=
  ∀ {d : ℕ} {p : ℝ≥0∞}, ℕ → ℝ → ℝ≥0∞ → EuclideanLp d p → ℝ≥0∞

def translateAeType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (h : Euclidean d) (f : EuclideanLp d p),
    translate h f =ᵐ[volume] fun x => f (x + h)

def translateEnormType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (h : Euclidean d) (f : EuclideanLp d p),
    ‖translate h f‖ₑ = ‖f‖ₑ

def differenceBoundType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (h : Euclidean d) (f : EuclideanLp d p),
    ‖difference m h f‖ₑ ≤ 2 ^ m * ‖f‖ₑ

def modulusMonotoneType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (m : ℕ) (f : EuclideanLp d p), Monotone (modulus m f)

def modulusMeasurableType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (m : ℕ) (f : EuclideanLp d p), Measurable (modulus m f)

def weightedModulusMeasurableType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} (m : ℕ) (s : ℝ) (f : EuclideanLp d p),
    Measurable (weightedModulus m s f)

def modulusBoundType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (f : EuclideanLp d p) (t : ℝ),
    modulus m f t ≤ 2 ^ m * ‖f‖ₑ

def dyadicSampleZeroBoundType : Prop :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ) (s : ℝ) (f : EuclideanLp d p),
    dyadicSample m s f 0 ≤ 2 ^ m * ‖f‖ₑ

/-- The continuous seminorm is controlled by the full sequence, and controls the tail. -/
def seminormComparisonType : Prop :=
  ∀ (s : ℝ) (q : ℝ≥0∞), 0 ≤ s → 1 ≤ q →
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞} (m : ℕ) (f : EuclideanLp d p),
        eLpNorm (weightedModulus m s f) q scaleMeasure ≤
          C * eLpNorm (dyadicSample m s f) q Measure.count ∧
        eLpNorm (fun k => dyadicSample m s f (k + 1)) q Measure.count ≤
          C * eLpNorm (weightedModulus m s f) q scaleMeasure

def normComparisonType : Prop :=
  ∀ (m : ℕ) (s : ℝ) (q : ℝ≥0∞), 0 < m → 0 < s → s < m → 1 ≤ q →
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : EuclideanLp d p),
        continuousNorm m s q f ≤ C * dyadicNorm m s q f ∧
        dyadicNorm m s q f ≤ C * continuousNorm m s q f

end

end Specs.FourierAN06.Scales.HigherDifference
