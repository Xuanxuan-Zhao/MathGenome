import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LogPSH

noncomputable section
open Filter Topology
namespace FourVolumes.AN05

/-- Only positive indices enter the hypotheses or affect the limsup. -/
def normalizedLog {m : ℕ} (b : ℕ → Cn m → ℂ) (j : ℕ) (w : Cn m) : EReal :=
  (↑((j : ℝ)⁻¹) : EReal) * ENNReal.log (ENNReal.ofReal ‖b j w‖)

namespace Specs
def uniformLogGrowth : Prop :=
  ∀ {m : ℕ} {W : Set (Cn m)} {b : ℕ → Cn m → ℂ} {c : ℝ},
    IsOpen W → (∀ j, 0 < j → HolomorphicOn (b j) W) →
    (∀ w ∈ W, ∃ M : ℝ, ∀ᶠ z in 𝓝 w, ∀ j, 0 < j → normalizedLog b j z ≤ M) →
    (∀ w ∈ W, limsup (fun j => normalizedLog b j w) atTop ≤ (c : EReal)) →
    ∀ K : Set (Cn m), IsCompact K → K ⊆ W →
      limsup (fun j => ⨆ w ∈ K, normalizedLog b j w) atTop ≤ (c : EReal)
end Specs
end FourVolumes.AN05
