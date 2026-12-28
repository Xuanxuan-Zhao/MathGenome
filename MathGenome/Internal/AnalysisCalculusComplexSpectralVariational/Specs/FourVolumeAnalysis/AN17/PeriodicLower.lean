import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicEnergy

open Filter
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17.PeriodicEnergy.Spec
open PrimitiveSpace

def periodicLower : Prop :=
  ∀ (a : ℝ → ℝ) (α β : ℝ), assumptions a α β →
  ∀ ε : ℕ → ℝ, (∀ j, 0 < ε j) → Tendsto ε atTop (𝓝 0) →
  ∀ (u : Velocity) (s : ℕ → Velocity), Tendsto s atTop (𝓝 u) →
    limit a u ≤ liminf (fun j => energy a (ε j) (s j)) atTop

end FourVolumeAnalysis.AN17.PeriodicEnergy.Spec
