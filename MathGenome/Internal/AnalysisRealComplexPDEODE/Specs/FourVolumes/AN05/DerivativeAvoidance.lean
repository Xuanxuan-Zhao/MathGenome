import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open MeasureTheory
namespace FourVolumes.AN05.Expected

/-- In slice coordinates with the other free variables fixed, the first
coordinate is t. Taking b = 0 gives global powers and b = a centered powers. -/
def derivativeAvoidance : Prop :=
  ∀ {n d : ℕ}, d ≤ n → ∀ {U : Set (Cn (d+1))} {f : Cn (d+1) → ℂ},
    HolomorphicOn f U → ∀ (a b : ℂ) {K : Set (Cn d)}, IsCompact K →
    (∀ z ∈ K, Fin.cons a z ∈ U) →
    let bad : Set (Cn (n+1)) := {c | ∃ z ∈ K, ∀ i : Fin (n+1),
      iteratedDeriv (i.val+1) (fun t : ℂ => f (Fin.cons t z) +
        ∑ j : Fin (n+1), c j * (t - b) ^ (j.val+1)) a = 0}
    IsCompact bad ∧ volume bad = 0

end FourVolumes.AN05.Expected
