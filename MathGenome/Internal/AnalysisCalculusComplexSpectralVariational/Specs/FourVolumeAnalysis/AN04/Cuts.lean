import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Wirtinger
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric Function
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

def cuts : Prop :=
  ∀ (K : Set ℂ), IsCompact K → IsConnected Kᶜ →
  ∀ (δ : ℝ), 0 < δ → ∀ (Φ : ℂ → ℂ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
  DifferentiableOn ℂ Φ {z | δ < infDist z Kᶜ} →
  ∃ (n : ℕ) (M : Fin n → Set ℂ) (a b : Fin n → ℂ) (E : Fin n → Set ℂ),
    (⋃ j, M j) = tsupport (dbar Φ) ∧ Pairwise (Disjoint on M) ∧
    ∀ j, MeasurableSet (M j) ∧ M j ⊆ ball (a j) (2 * δ) ∧ a j ∉ K ∧
      IsCompact (E j) ∧ IsConnected (E j) ∧ E j ⊆ closedBall (a j) (2 * δ) ∧
      Disjoint (E j) K ∧ a j ∈ E j ∧ b j ∈ E j ∧ ‖b j - a j‖ = 2 * δ

end FourVolumeAnalysis.AN04.Expected
