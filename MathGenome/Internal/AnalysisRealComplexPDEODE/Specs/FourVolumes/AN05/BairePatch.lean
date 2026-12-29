import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo

open Metric
namespace FourVolumes.AN05.Expected

/-- The first coordinate is scalar. The remaining open sets may in particular
be the nested polydiscs in the proof of Hartogs' theorem. -/
def bairePatch : Prop :=
  ∀ {m : ℕ} {z₀ : ℂ} {δ : ℝ} {W W₁ : Set (Cn m)} {f : Cn (m + 1) → ℂ},
    0 < δ → IsOpen W → IsOpen W₁ → IsCompact (closure W) → closure W ⊆ W₁ →
    (∀ w ∈ W₁, DifferentiableOn ℂ (fun z : ℂ => f (Fin.cons z w)) (ball z₀ (4 * δ))) →
    (∀ z ∈ ball z₀ (4 * δ), HolomorphicOn (fun w : Cn m => f (Fin.cons z w)) W₁) →
    ∃ p ∈ ball z₀ δ, ∃ ε : ℝ, 0 < ε ∧ ball p ε ⊆ ball z₀ δ ∧
      (∃ k : ℕ, ∀ z ∈ ball p ε, ∀ w ∈ closure W, ‖f (Fin.cons z w)‖ ≤ (k : ℝ)) ∧
      HolomorphicOn f {x | x 0 ∈ ball p ε ∧ Fin.tail x ∈ W}

end FourVolumes.AN05.Expected
