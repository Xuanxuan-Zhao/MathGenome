import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The upper half-space data and conical square functional of AN06-C06-09. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Hardy.ConicalSquareDefinition

open RealHardyDefinitions

/-- A spatial point and a strictly positive scale. -/
abbrev UpperHalfSpace (d : ℕ) := Euclidean d × Scale

/-- Lebesgue measure `dt` on the positive scales. -/
def scaleVolume : Measure Scale :=
  (volume : Measure ℝ).comap Subtype.val

/-- The scale measure `dt / t^k`. -/
def scaleMeasure (k : ℕ) : Measure Scale :=
  scaleVolume.withDensity fun t => ENNReal.ofReal ((t.val ^ k)⁻¹)

/-- The open cone of aperture one based at `x`. -/
def cone {d : ℕ} (x : Euclidean d) : Set (UpperHalfSpace d) :=
  {z | dist z.1 x < z.2.val}

/-- The integral of the squared modulus over the cone with measure `dy dt / t^(d+1)`. -/
def coneSquare {d : ℕ} (F : UpperHalfSpace d → ℂ) (x : Euclidean d) : ℝ≥0∞ :=
  ∫⁻ z in cone x, ‖F z‖ₑ ^ (2 : ℕ) ∂((volume : Measure (Euclidean d)).prod
    (scaleMeasure (d + 1)))

/-- The extended nonnegative square root of the cone integral. -/
def conicalSquare {d : ℕ} (F : UpperHalfSpace d → ℂ) (x : Euclidean d) : ℝ≥0∞ :=
  coneSquare F x ^ (1 / 2 : ℝ)

/-- The operator `Q_t f = ψ_t * f`. Applying it with kernel `Φ` gives `Φ_R * f` at scale `R`. -/
def Q {d : ℕ} (ψ : Schwartz d) (f : Tempered d) (t : Scale) (y : Euclidean d) : ℂ :=
  convolve ψ f t y

/-- The conical square function `S_ψ f` of a tempered distribution. -/
def squareFunction {d : ℕ} (ψ : Schwartz d) (f : Tempered d) (x : Euclidean d) : ℝ≥0∞ :=
  conicalSquare (fun z => Q ψ f z.2 z.1) x

def UpperHalfSpaceType := ℕ → Type
def ScaleVolumeType := Measure Scale
def ScaleMeasureType := ℕ → Measure Scale
def ConeType := ∀ {d : ℕ}, Euclidean d → Set (UpperHalfSpace d)
def ConeSquareType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → Euclidean d → ℝ≥0∞
def ConicalSquareType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → Euclidean d → ℝ≥0∞
def QType := ∀ {d : ℕ}, Schwartz d → Tempered d → Scale → Euclidean d → ℂ
def SquareFunctionType := ∀ {d : ℕ}, Schwartz d → Tempered d → Euclidean d → ℝ≥0∞

def IsOpenCone : Prop := ∀ {d : ℕ} (x : Euclidean d), IsOpen (cone x)

def ConicalSquareSq : Prop :=
  ∀ {d : ℕ} (F : UpperHalfSpace d → ℂ) (x : Euclidean d),
    conicalSquare F x ^ (2 : ℕ) = coneSquare F x

/-- The set integral equals the iterated integral over the source's ball slices. -/
def ConeSquareIterated : Prop :=
  ∀ {d : ℕ} (F : UpperHalfSpace d → ℂ), Measurable F → ∀ x : Euclidean d,
    coneSquare F x =
      ∫⁻ t : Scale, (∫⁻ y in Metric.ball x t.val, ‖F (y, t)‖ₑ ^ (2 : ℕ) ∂volume)
        ∂(scaleMeasure (d + 1))

def MeasurableConicalSquare : Prop :=
  ∀ {d : ℕ} (F : UpperHalfSpace d → ℂ), Measurable F → Measurable (conicalSquare F)

end Specs.FourierAN06.Hardy.ConicalSquareDefinition
