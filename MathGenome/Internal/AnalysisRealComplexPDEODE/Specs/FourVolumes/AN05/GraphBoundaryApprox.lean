import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphLocalReduction

open TopologicalSpace
open scoped ContDiff

namespace FourVolumes.AN05.D01_GRAPH

/-- Boundary case of local joint graph approximation in Lemma 6.2.
The approximated form has degree q+1. -/
def Expected.boundary_local : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → SmoothBoundedDomain (n := n) Ω → IsDefiningFunction ∞ Ω r →
    UpToClosure 2 Ω φ → ∀ x ∈ jointGraph Ω φ q,
    ∀ p ∈ frontier (Ω : Set (Cn n)), LocalApprox Ω φ q x.1 p

end FourVolumes.AN05.D01_GRAPH
