import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

namespace FourVolumes.AN05.Expected

/-- Corollary 1.7. The ambient open set need not be connected. -/
def isolatedPuncture : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)} {a : Cn n} {f : Cn n → ℂ},
    2 ≤ n → IsOpen D → a ∈ D → HolomorphicOn f (D \ {a}) →
    ∃ g : Cn n → ℂ, HolomorphicOn g D ∧ Set.EqOn g f (D \ {a})

end FourVolumes.AN05.Expected
