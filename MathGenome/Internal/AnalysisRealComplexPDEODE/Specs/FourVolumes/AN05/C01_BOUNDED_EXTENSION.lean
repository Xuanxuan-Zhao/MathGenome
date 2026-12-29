import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

open Filter Topology
namespace FourVolumes.AN05.Expected

def boundedExtension : Prop :=
  ∀ {n : ℕ} {U Z : Set (Cn n)} {f : Cn n → ℂ},
    IsAnalyticSubset U Z →
    (∀ x ∈ U, ¬ connectedComponentIn U x ⊆ Z) →
    HolomorphicOn f (U \ Z) →
    (∀ x ∈ Z, ∃ M : ℝ, ∀ᶠ y in 𝓝[U \ Z] x, ‖f y‖ ≤ M) →
    ∃ F : Cn n → ℂ, HolomorphicOn F U ∧ Set.EqOn F f (U \ Z) ∧
      ∀ G : Cn n → ℂ, HolomorphicOn G U → Set.EqOn G f (U \ Z) → Set.EqOn G F U

end FourVolumes.AN05.Expected
