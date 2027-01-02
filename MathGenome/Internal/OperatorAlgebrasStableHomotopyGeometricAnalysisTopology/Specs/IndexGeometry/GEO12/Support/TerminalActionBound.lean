import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DistanceCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Specs.IndexGeometry.GEO12.TerminalActionBound
open _root_.IndexGeometry.GEO12.SupportDistribution _root_.IndexGeometry.GEO12.DistanceCutoff

def Q {n : ℕ} (G : MetricField 1 n) (z : Space n) (v : V n) :=
  ∑ i, ∑ j, G z i j * v i * v j

def move {n : ℕ} (c : ℝ → V n) (a b : ℝ) (x : V n) (s : ℝ) :=
  c s + ((s-a)/(b-a)) • (x-c b)

def bound : Prop :=
  ∀ {n : ℕ} (U : Set (Space n)) (G : MetricField 1 n), Regular U G →
  ∀ z ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall z ρ ⊆ U ∧
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (τ : V 1) (a b : ℝ), a < b → b-a = δ →
  ∀ c : ℝ → V n, (∀ s ∈ Icc a b, ContDiffAt ℝ 1 c s) →
  (∀ s ∈ Icc a b, (τ,c s) ∈ Metric.closedBall z ρ) →
  (∀ s ∈ Icc a b, Q G (τ,c s) (deriv c s) = 1) →
  (∀ᶠ x in 𝓝 (c b), ∀ s ∈ Icc a b, (τ,move c a b x s) ∈ U) ∧
  ∃ f : V n → ℝ, f (c b) = b ∧ ∀ᶠ x in 𝓝 (c b),
    ContDiffAt ℝ ∞ f x ∧ (∀ i j, |dx (fun y => dx f y j) x i| ≤ C) ∧
    a + ((1/2:ℝ) * (∫ s in a..b, Q G (τ,move c a b x s)
      (deriv c s + (1/(b-a)) • (x-c b))) + (b-a)/2) ≤ f x
end Specs.IndexGeometry.GEO12.TerminalActionBound
