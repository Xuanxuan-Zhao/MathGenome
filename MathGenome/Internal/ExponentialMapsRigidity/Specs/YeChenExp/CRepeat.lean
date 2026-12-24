import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CCluster

open Filter
open scoped Topology

namespace Specs.YeChenExp.CRepeat

/-- The repeated inverse branch and the forward return in the same rescaled
coordinate. Tail convergence and convergence along a free ultrafilter are both
instances of the filter parameter. -/
def repeatedHistoryBranch_type : Prop :=
  ∀ (l : Filter ℕ), l ≤ atTop →
    ∀ (F : ℂ → ℂ) (τ : ℕ → ℂ ≃ᵃ[ℂ] ℂ) (r : ℕ → ℝ)
      (A L : ℕ → ℕ) (h : ℕ → ℕ → ℂ → ℂ) (S : ℕ → Finset ℕ) (ρ : ℕ → ℕ → ℝ),
    (∀ᶠ n in l, CHistoryDef.IsAffineInverseHistory F (τ n) (r n) (L n) (h n)) →
    (∀ᶠ n in l, ∀ j ∈ S n, A n < j ∧ j ≤ L n ∧ 0 < ρ n j) →
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in l, ∀ j ∈ S n,
      c * ρ n j ≤ r n * ‖deriv (h n j) 0‖ ∧ r n * ‖deriv (h n j) 0‖ ≤ C * ρ n j) →
    (∀ η : ℝ, 0 < η → Tendsto (fun n =>
      CHistoryDef.shortIntervalMultiplicity η (A n) (S n) (CHistoryDef.historyMark (h n)) (ρ n))
      l atTop) →
    ∃ I D : ℕ → ℕ,
      (∀ᶠ n in l, I n ∈ S n ∧ I n + D n ∈ S n ∧ 0 < D n) ∧
      Tendsto (fun n => (D n : ℝ) / ((I n : ℝ) - A n)) l (𝓝 0) ∧
      TendstoUniformlyOn
        (fun n Z => CHistoryDef.normalizedBranch (τ n) (h n) (D n) ((r n : ℂ) * Z) / (r n : ℂ))
        id l (Metric.closedBall (0 : ℂ) (1 / 2)) ∧
      (∀ᶠ n in l, ∀ j ≤ I n, ∀ v ∈ Base.disk 0 (r n / 2),
        h n (j + D n) v = h n j (CHistoryDef.normalizedBranch (τ n) (h n) (D n) v)) ∧
      TendstoUniformlyOn
        (fun n Z => (τ n).symm ((F^[D n]) ((τ n) ((r n : ℂ) * Z))) / (r n : ℂ))
        id l (Metric.closedBall (0 : ℂ) (1 / 8))

/-- For short-interval counts, energy decay on each set of indices with a
fixed bound for a fixed window width forces divergence if the energy has an
eventual positive lower bound. -/
def shortIntervalMultiplicity_tendsto_of_energy_type : Prop :=
  ∀ (l : Filter ℕ) (A : ℕ → ℕ) (S : ℕ → Finset ℕ) (y : ℕ → ℕ → ℂ)
    (ρ : ℕ → ℕ → ℝ) (E : ℕ → ℝ),
    (∀ᶠ n in l, 0 ≤ E n) →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l, c ≤ E n) →
    (∀ η : ℝ, 0 < η → ∀ M : ℕ,
      Tendsto E (l ⊓ 𝓟 {n | CHistoryDef.shortIntervalMultiplicity η (A n) (S n) (y n) (ρ n) ≤ M})
        (𝓝 0)) →
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n => CHistoryDef.shortIntervalMultiplicity η (A n) (S n) (y n) (ρ n)) l atTop

end Specs.YeChenExp.CRepeat
