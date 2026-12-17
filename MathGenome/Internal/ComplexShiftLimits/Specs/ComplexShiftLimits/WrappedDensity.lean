import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter MeasureTheory Set
open scoped Topology

namespace ComplexShiftLimits.WrappedDensitySpec

noncomputable section

/-- The Lebesgue density of the unwrapped angle. -/
def angleDensity (k : ℕ) (b x : ℝ) : ℝ :=
  if (b > 0 ∧ b ≤ x) ∨ (b < 0 ∧ x ≤ b) then
    |b| ^ ((1 : ℝ) / k) / k * |x| ^ (-1 - (1 : ℝ) / k)
  else 0

def angleLaw (k : ℕ) (b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => b / u ^ k)

/-- The (2\pi)-periodized density in a real angular coordinate. -/
def wrappedDensity (k : ℕ) (b x : ℝ) : ℝ :=
  ∑' n : ℤ, angleDensity k b (x + (2 * Real.pi) * n)

def wrappedLaw (k : ℕ) (b : ℝ) : Measure Circle :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Circle.exp (b / u ^ k))

def angleDensityType := type_of% angleDensity
def angleLawType := type_of% angleLaw
def wrappedDensityType := type_of% wrappedDensity
def wrappedLawType := type_of% wrappedLaw

def angleLawDensityStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 →
    angleLaw k b = volume.withDensity (fun x => ENNReal.ofReal (angleDensity k b x))

def wrappedLawDensityStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 →
    wrappedLaw k b =
      (((volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))).withDensity
        (fun x => ENNReal.ofReal (wrappedDensity k b x))).map Circle.exp

def wrappedDensityUniformStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 → ∀ a c : ℝ,
    TendstoUniformlyOn
      (fun s : Finset ℤ => fun x => ∑ n ∈ s, angleDensity k b (x + (2 * Real.pi) * n))
      (wrappedDensity k b) atTop (Icc a c)

def wrappedDensityPeriodicStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), Function.Periodic (wrappedDensity k b) (2 * Real.pi)

def wrappedDensityPositiveStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 → ∀ x, 0 < wrappedDensity k b x

def wrappedDensityContinuousStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 → ∀ x,
    (∀ n : ℤ, x + (2 * Real.pi) * n ≠ b) → ContinuousAt (wrappedDensity k b) x

def wrappedDensityJumpStatement : Prop :=
  ∀ (k : ℕ) (b : ℝ), 0 < k → b ≠ 0 →
    ∀ x, (∃ n : ℤ, x + (2 * Real.pi) * n = b) →
      ∃ l r : ℝ, Tendsto (wrappedDensity k b) (𝓝[<] x) (𝓝 l) ∧
        Tendsto (wrappedDensity k b) (𝓝[>] x) (𝓝 r) ∧ r - l = 1 / ((k : ℝ) * b)

end
end ComplexShiftLimits.WrappedDensitySpec
