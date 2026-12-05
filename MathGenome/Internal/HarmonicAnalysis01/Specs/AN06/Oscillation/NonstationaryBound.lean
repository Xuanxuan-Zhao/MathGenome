import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set
open scoped Interval

namespace AN06.Oscillation.NonstationaryBound

/-- The supremum norm of the amplitude on the closed interval. -/
noncomputable def intervalSupNorm (u : ℝ → ℂ) (a b : ℝ) : ℝ :=
  sSup ((fun t => ‖u t‖) '' Icc a b)

/-- The quantitative bound from one integration by parts. -/
noncomputable def bound (φ : ℝ → ℝ) (u : ℝ → ℂ) (a b μ freq : ℝ) : ℝ :=
  |freq|⁻¹ *
    ((2 * intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)) / μ +
      intervalSupNorm u a b *
        (∫ t in a..b,
          |derivWithin (derivWithin φ (Icc a b)) (Icc a b) t| /
            |derivWithin φ (Icc a b) t| ^ 2))

end AN06.Oscillation.NonstationaryBound

namespace Specs.AN06.Oscillation

open _root_.AN06.Oscillation.NonstationaryBound

/-- On a singleton the integral is zero for any choice of endpoint derivative. -/
def nonstationary_bound_type : Prop :=
  ∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq : ℝ),
    a ≤ b →
    ContDiffOn ℝ 2 φ (Icc a b) →
    ContDiffOn ℝ 1 u (Icc a b) →
    0 < μ →
    (a < b → ∀ t ∈ Icc a b, μ ≤ |derivWithin φ (Icc a b) t|) →
    freq ≠ 0 →
    ‖∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤
      bound φ u a b μ freq

def nonstationary_bound_le_of_monotone_type : Prop :=
  ∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq : ℝ),
    a ≤ b →
    ContDiffOn ℝ 2 φ (Icc a b) →
    ContDiffOn ℝ 1 u (Icc a b) →
    0 < μ →
    (a < b → ∀ t ∈ Icc a b, μ ≤ |derivWithin φ (Icc a b) t|) →
    freq ≠ 0 →
    (MonotoneOn (derivWithin φ (Icc a b)) (Icc a b) ∨
      AntitoneOn (derivWithin φ (Icc a b)) (Icc a b)) →
    bound φ u a b μ freq ≤
      (3 * intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)) /
        (|freq| * μ)

def nonstationary_bound_of_monotone_type : Prop :=
  ∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq : ℝ),
    a ≤ b →
    ContDiffOn ℝ 2 φ (Icc a b) →
    ContDiffOn ℝ 1 u (Icc a b) →
    0 < μ →
    (a < b → ∀ t ∈ Icc a b, μ ≤ |derivWithin φ (Icc a b) t|) →
    freq ≠ 0 →
    (MonotoneOn (derivWithin φ (Icc a b)) (Icc a b) ∨
      AntitoneOn (derivWithin φ (Icc a b)) (Icc a b)) →
    ‖∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤
      (3 * intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)) /
        (|freq| * μ)

end Specs.AN06.Oscillation
