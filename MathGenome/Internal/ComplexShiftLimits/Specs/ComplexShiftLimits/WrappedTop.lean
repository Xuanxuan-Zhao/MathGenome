import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WrappedDensity
import Mathlib.MeasureTheory.Measure.Haar.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.WrappedTopSpec
open Classical

/-- The normalized Haar measure on the unit circle. -/
noncomputable abbrev haar : Measure Circle := Measure.haarMeasure ⊤

def identificationStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 →
    WrappedDensitySpec.wrappedLaw k b ≪ haar ∧
    haar ≪ WrappedDensitySpec.wrappedLaw k b ∧
    NullSingletonClass (WrappedDensitySpec.wrappedLaw k b) ∧
    WrappedDensitySpec.wrappedLaw k b ≠ haar ∧
    ∀ (c : ℝ), c ≠ 0 → ∀ z : Circle,
      (WrappedDensitySpec.wrappedLaw k b).map (fun w => z * w) =
        WrappedDensitySpec.wrappedLaw k c → b = c ∧ z = 1

/-- The signed jump is read from the normalized masses of adjacent open arcs. -/
noncomputable def arcJumpStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 → ∀ x : ℝ,
    ∃ l r : ℝ,
      Tendsto (fun h : ℝ =>
        ((WrappedDensitySpec.wrappedLaw k b) (Circle.exp '' Ioo (x - h) x)).toReal / h)
        (𝓝[>] 0) (𝓝 l) ∧
      Tendsto (fun h : ℝ =>
        ((WrappedDensitySpec.wrappedLaw k b) (Circle.exp '' Ioo x (x + h))).toReal / h)
        (𝓝[>] 0) (𝓝 r) ∧
      r - l = if Circle.exp x = Circle.exp b then 1 / ((k : ℝ) * b) else 0

def powerStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ) (m : ℕ), 0 < k → b ≠ 0 → 0 < m →
    (WrappedDensitySpec.wrappedLaw k b).map (fun z => z ^ m) =
      WrappedDensitySpec.wrappedLaw k ((m : ℝ) * b)

end ComplexShiftLimits.WrappedTopSpec
