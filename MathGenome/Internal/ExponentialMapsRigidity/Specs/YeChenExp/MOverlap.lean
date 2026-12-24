import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAffineTimes

open Filter Metric
open scoped Topology

namespace Specs.YeChenExp.MOverlap

open MCompactSetup Limits

/-- Uniform control of all charts at times comparable to a positive affine return. -/
def bounded_charts_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < P n) → HasAffineLimit d s P a b →
    ∀ C R ε : ℝ, 0 < R → 0 < ε →
      ∀ᶠ n in freeFilter ultra, ∀ t : ℤ, |(t : ℝ)| ≤ C * (P n : ℝ) →
        closedBall 0 R ⊆ orbitDomain d s n t ∧
        (∀ k ∈ intermediateTimes t, ∀ z ∈ closedBall 0 R,
          infDist (phi d s n k z) d.K < ε) ∧
        deriv (phi d s n t) 0 ≠ 0 ∧
        ∀ z ∈ closedBall 0 R,
          ‖(phi d s n t z - phi d s n t 0) / deriv (phi d s n t) 0 - z‖ < ε ∧
          ‖deriv (phi d s n t) z / deriv (phi d s n t) 0 - 1‖ < ε

/-- A sequence of bounded overlaps has a transition in the affine time group. -/
def overlap_affine_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < P n) → HasAffineLimit d s P a b →
    ∀ (t u : ℕ → ℤ) (z w : ℕ → ℂ) (C R : ℝ),
      (∀ᶠ n in freeFilter ultra,
        |(t n : ℝ)| ≤ C * (P n : ℝ) ∧ |(u n : ℝ)| ≤ C * (P n : ℝ) ∧
        z n ∈ closedBall 0 R ∧ w n ∈ closedBall 0 R ∧
        phi d s n (t n) (z n) = phi d s n (u n) (w n)) →
      (Germ.ofFun (fun n => t n - u n) : Time (freeFilter ultra) ℤ) ∈ affineTimes d s ∧
      ∀ᶠ n in freeFilter ultra, normalizedReturn d s n (t n - u n) (z n) = w n

/-- In the translation case, the approximation of the overlap transition is uniform
in both the times and the overlap points, and on each fixed closed test disk. -/
def overlap_translation_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (P : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < P n) → HasAffineLimit d s P a b →
    ∀ (j : ℕ → ℤ) (β : ℂ), HasAffineLimit d s j 1 β → β ≠ 0 →
    ∀ C R S ε : ℝ, 0 < ε →
      ∀ᶠ n in freeFilter ultra, ∀ (t u : ℤ) (z w : ℂ),
        |(t : ℝ)| ≤ C * (P n : ℝ) → |(u : ℝ)| ≤ C * (P n : ℝ) →
        z ∈ closedBall 0 R → w ∈ closedBall 0 R →
        phi d s n t z = phi d s n u w →
        closedBall 0 S ⊆ orbitDomain d s n (t - u) ∧
        normalizedReturn d s n (t - u) z = w ∧
        ∀ v ∈ closedBall 0 S,
          ‖normalizedReturn d s n (t - u) v - (v + (w - z))‖ < ε ∧
          ‖deriv (normalizedReturn d s n (t - u)) v - 1‖ < ε

end Specs.YeChenExp.MOverlap
