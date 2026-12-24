import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MOverlap
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open Filter
open scoped Topology

namespace Specs.YeChenExp.MTimeRank

open MCompactSetup Limits

/-- Three returns comparable to a positive affine time have linearly dependent
time-displacement vectors in the translation case. -/
def time_rank_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra)
    (j : ℕ → ℤ) (β : ℂ), HasAffineLimit d s j 1 β → β ≠ 0 →
    ∀ (P : ℕ → ℤ) (a B : ℂ),
      (∀ᶠ n in freeFilter ultra, 0 < P n) → HasAffineLimit d s P a B →
    ∀ (p : Fin 3 → ℕ → ℤ) (r : Fin 3 → ℝ) (b : Fin 3 → ℂ),
      (∀ i, HasAffineLimit d s (p i) 1 (b i)) →
      (∀ i, EventuallyBoundedBy (freeFilter ultra) (fun n => |(p i n : ℝ)|)
        (fun n => (P n : ℝ))) →
      (∀ i, Tendsto (fun n => (p i n : ℝ) / (P n : ℝ)) (freeFilter ultra) (𝓝 (r i))) →
      ¬ LinearIndependent ℝ (fun i => (r i, b i))

end Specs.YeChenExp.MTimeRank
