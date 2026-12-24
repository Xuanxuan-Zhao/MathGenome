import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory

noncomputable section

namespace YeChenII.RtStripSpec

abbrev strip (lo hi : ℝ) : Set ℂ :=
  RtEndChartSpec.strip true lo (some hi)

def rectangle (left right lo hi : ℝ) : Set ℂ :=
  {z ∈ strip lo hi | left < z.re ∧ z.re < right}

def PeriodicOn (a : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ U, z + (a : ℂ) ∈ U → f (z + (a : ℂ)) = f z

def mean (a : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (a : ℂ)⁻¹ * (∫ t in (0 : ℝ)..a, f (z + (t : ℂ)))

def periodicRectangleExtension_type : Prop :=
  ∀ (a left right lo hi : ℝ) (f : ℂ → ℂ),
    0 < a → a < right - left →
    DifferentiableOn ℂ f (rectangle left right lo hi) →
    PeriodicOn a (rectangle left right lo hi) f →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (strip lo hi) ∧ PeriodicOn a (strip lo hi) F ∧
      EqOn F f (rectangle left right lo hi) ∧
      ∀ z ∈ strip lo hi, ∃ j : ℤ, z + (j : ℂ) * (a : ℂ) ∈ rectangle left right lo hi ∧
        F z = f (z + (j : ℂ) * (a : ℂ))

def periodicStripMean_type : Prop :=
  ∀ (a lo hi : ℝ) (f : ℂ → ℂ),
    0 < a → DifferentiableOn ℂ f (strip lo hi) → PeriodicOn a (strip lo hi) f →
    ∀ z ∈ strip lo hi, ∀ w ∈ strip lo hi, mean a f z = mean a f w

def periodicStripDecay_type : Prop :=
  ∀ (a lo hi M : ℝ) (f : ℂ → ℂ),
    0 < a → DifferentiableOn ℂ f (strip lo hi) → PeriodicOn a (strip lo hi) f →
    (∀ z ∈ strip lo hi, ‖f z‖ ≤ M) →
    ∀ (s : ℝ) (z : ℂ), a ≤ s → lo + s ≤ z.im → z.im + s ≤ hi →
      ‖f z - mean a f z‖ ≤ 4 * M * Real.exp (-(2 * Real.pi) * (s / a))

def periodicStripMaximum_type : Prop :=
  ∀ (a lo hi y₁ y₂ M : ℝ) (f : ℂ → ℂ),
    0 < a → lo < y₁ → y₁ < y₂ → y₂ < hi →
    DifferentiableOn ℂ f (strip lo hi) → PeriodicOn a (strip lo hi) f →
    (∀ z, z.im = y₁ ∨ z.im = y₂ → ‖f z‖ ≤ M) →
    ∀ z, y₁ ≤ z.im → z.im ≤ y₂ → ‖f z‖ ≤ M

end YeChenII.RtStripSpec
