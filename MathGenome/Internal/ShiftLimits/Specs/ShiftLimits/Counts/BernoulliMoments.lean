import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks

open Filter
open scoped Topology

namespace ShiftLimits.BernoulliMomentsSpec

noncomputable section

/-- The expectation of the (k)-th power under the finite product Bernoulli law.
The subset (A) is the set of successful prime trials. -/
def moment (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ P.powerset,
    (∏ p ∈ A, (1 : ℝ) / p) * (∏ p ∈ P \ A, (1 - (1 : ℝ) / p)) *
      (∑ p ∈ P, c p * ((if p ∈ A then 1 else 0) - (1 : ℝ) / p)) ^ k

/-- Any retained subset of the primes is allowed, including the empty subset. -/
def convergence : Prop :=
  ∀ (N : ℕ → ℕ+) (P : ℕ → Finset ℕ) (c : ℕ → ℕ → ℝ) (v : ℝ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ j, P j ⊆ MarksSpec.primesUpTo (N j)) →
    Tendsto (fun j => ↑((P j).sup fun p => ‖c j p‖₊)) atTop (𝓝 0) →
    Tendsto (fun j => ∑ p ∈ P j, c j p ^ 2 * ((1 : ℝ) / p) * (1 - (1 : ℝ) / p))
      atTop (𝓝 v) →
    (∀ k : ℕ, Tendsto (fun j => moment (P j) (c j) (2 * k + 1)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun j => moment (P j) (c j) (2 * k)) atTop
      (𝓝 (((2 * k).factorial : ℝ) * v ^ k / (2 ^ k * (k.factorial : ℝ)))))

end

end ShiftLimits.BernoulliMomentsSpec
