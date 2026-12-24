import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter Set

namespace Specs.YeChenExp.M152

open Exp Limits Scales MRescale MSingularSet

/-- Lemma 15.2. A positive-time identity limit on a disk cannot meet the
component at zero of the complement of the limiting singular orbit. -/
def no_identity_limit_on_singular_complement_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : ℝ)
    (n l : ℕ → ℕ) (z : ℂ) (ρ : ℝ),
    c ≠ 0 → Recurs c → IsScale U r → 0 < δ → 0 < ρ →
    (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
    (∀ᶠ k in freeFilter U, 1 ≤ l k ∧ l k ≤ n k) →
    (Metric.ball z ρ ∩ singularComplementComponent c U r n).Nonempty →
    ¬ HolomorphicConvergesOn (freeFilter U) (fun _ => Metric.ball z ρ)
      (Metric.ball z ρ) (rescaledIterate c r l) id

end Specs.YeChenExp.M152
