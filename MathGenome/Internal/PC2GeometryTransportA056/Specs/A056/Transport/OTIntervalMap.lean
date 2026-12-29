import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRealLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory Set
namespace A056.OT.IntervalMap
noncomputable section

def Density (μ : ProbabilityMeasure ℝ) (f : ℝ → ℝ) (a b m M : ℝ) : Prop :=
  a < b ∧ 0 < m ∧ IntegrableOn f (Icc a b) ∧
  (∀ᵐ x ∂volume.restrict (Icc a b), m ≤ f x ∧ f x ≤ M) ∧
  ∀ s : Set ℝ, MeasurableSet s →
    (μ : Measure ℝ).real s = ∫ x in s ∩ Icc a b, f x

def cumulative (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (μ : Measure ℝ).real (Iic x)

def Regular (μ : ProbabilityMeasure ℝ) (a b : ℝ) : Prop :=
  Continuous (cumulative μ) ∧ StrictMonoOn (cumulative μ) (Icc a b) ∧
  BijOn (cumulative μ) (Icc a b) (Icc 0 1) ∧
  cumulative μ a = 0 ∧ cumulative μ b = 1

def Spec.transport : Prop :=
  ∀ {μ ν : ProbabilityMeasure ℝ} {f g : ℝ → ℝ} {a b c d m M n N : ℝ},
  Density μ f a b m M → Density ν g c d n N →
  Regular μ a b ∧ Regular ν c d ∧
  ∃ T u : ℝ → ℝ,
    (∀ x, T x ∈ Icc c d ∧ cumulative ν (T x) = cumulative μ x) ∧
    BijOn T (Icc a b) (Icc c d) ∧ StrictMonoOn T (Icc a b) ∧
    (∀ x ≤ a, T x = c) ∧ (∀ x ≥ b, T x = d) ∧
    (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      m / N * |y - x| ≤ |T y - T x| ∧ |T y - T x| ≤ M / n * |y - x|) ∧
    Continuous T ∧ Monotone T ∧ ConvexOn ℝ univ u ∧ (∀ x, HasDerivAt u (T x) x) ∧
    let cost : ℝ × ℝ → EReal := fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)
    IsOptimalMap cost μ ν T ∧
    ∀ S, IsOptimalMap cost μ ν S → S =ᵐ[(μ : Measure ℝ)] T
end
end A056.OT.IntervalMap
