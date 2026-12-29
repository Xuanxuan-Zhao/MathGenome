import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Expected

/-- Extensions are unique as functions on D. -/
def hartogsHole : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {D K : Set (Cn n)}, IsDomain D → K ⊆ D →
    IsCompact K → IsPreconnected (D \ K) → ∀ f : Cn n → ℂ,
    HolomorphicOn f (D \ K) →
    ∃ F : Cn n → ℂ, HolomorphicOn F D ∧ Set.EqOn F f (D \ K) ∧
      ∀ G : Cn n → ℂ, HolomorphicOn G D → Set.EqOn G f (D \ K) → Set.EqOn G F D

end FourVolumes.AN05.Expected
