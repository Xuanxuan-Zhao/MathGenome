import Mathlib.Topology.Instances.Real.Lemmas

open Set

namespace Specs.FourVolumes.AN01

/-- The arbitrary starting endpoints witness nonemptiness and properness. -/
def rationalCutBisection : Prop :=
  ∀ (L : Set ℚ) (a b : ℚ),
    (∀ ⦃q r : ℚ⦄, q ∈ L → r < q → r ∈ L) →
    a ∈ L → b ∉ L →
    ∃ (l u : ℕ → ℚ) (s : ℝ), l 0 = a ∧ u 0 = b ∧
      (∀ n : ℕ, l n ∈ L ∧ u n ∉ L ∧ l n < u n ∧
        l n ≤ l (n+1) ∧ u (n+1) ≤ u n ∧
        u n - l n = (1/2 : ℚ)^n * (b - a) ∧
        (let m := (l n + u n) / 2
         (m ∈ L → l (n+1) = m ∧ u (n+1) = u n) ∧
         (m ∉ L → l (n+1) = l n ∧ u (n+1) = m))) ∧
      (⋂ n, Icc (l n : ℝ) (u n : ℝ)) = {s} ∧
      IsLUB ((fun q : ℚ => (q : ℝ)) '' L) s ∧
      {q : ℚ | (q : ℝ) < s} ⊆ L ∧ L ⊆ {q : ℚ | (q : ℝ) ≤ s} ∧
      ((¬ ∃ q, IsGreatest L q) → {q : ℚ | (q : ℝ) < s} = L) ∧
      ∀ n : ℕ, |((l n : ℝ) + (u n : ℝ)) / 2 - s| ≤
        (1/2 : ℝ)^(n+1) * ((b : ℝ) - (a : ℝ))

end Specs.FourVolumes.AN01
