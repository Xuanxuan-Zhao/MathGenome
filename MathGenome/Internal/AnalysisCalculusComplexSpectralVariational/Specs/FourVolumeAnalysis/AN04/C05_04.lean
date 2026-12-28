import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.Basic

namespace Specs.FourVolumeAnalysis.AN04.C05_04

/-- Uniform closure via arbitrary positive tolerances. Only the restriction
of the ambient function to K enters either side. -/
def mergelyan : Prop :=
  ∀ (K : Set ℂ), IsCompact K → IsConnected Kᶜ → ∀ f : ℂ → ℂ,
    (∀ ε : ℝ, 0 < ε → ∃ P : Polynomial ℂ, ∀ z ∈ K, ‖f z - P.eval z‖ < ε) ↔
      ContinuousOn f K ∧ DifferentiableOn ℂ f (interior K)

end Specs.FourVolumeAnalysis.AN04.C05_04
