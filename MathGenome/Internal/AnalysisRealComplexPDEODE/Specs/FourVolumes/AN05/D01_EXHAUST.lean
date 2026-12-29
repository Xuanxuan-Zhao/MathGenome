import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Boundary
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH

open scoped ContDiff
namespace FourVolumes.AN05.Expected

def smoothSubdomains : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsDomain D → IsPseudoconvex D →
    ∃ G : ℕ → Set (Cn n), (⋃ i, G i) = D ∧
      ∀ i, (G i).Nonempty ∧ IsCompact (closure (G i)) ∧ closure (G i) ⊆ D ∧
        closure (G i) ⊆ G (i+1) ∧
        ∃ r : Cn n → ℝ, IsDefiningFunction ∞ (G i) r ∧
          ∀ z ∈ frontier (G i), ∀ v : Cn n, v ≠ 0 →
            (leviForm r z v).im = 0 ∧ 0 < (leviForm r z v).re

end FourVolumes.AN05.Expected
