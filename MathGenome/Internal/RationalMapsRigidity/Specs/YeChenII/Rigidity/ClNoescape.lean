import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents

open Set Filter
open scoped Topology

namespace YeChenII.ClNoescapeSpec

open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DynSpec (fatouSet fatouComponent HasExactPeriod)
open CyclesSpec (returnMultiplier)

/-- Every first-return orbit in the periodic Fatou component has a subsequence
converging to a point of that component, under the stated multiplier conditions. -/
def periodicFatou_noEscape_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    (∀ (a : S) (p : ℕ), HasExactPeriod f a p → ‖returnMultiplier f a p‖ ≠ 1) →
    ∀ {z : S}, z ∈ fatouSet f → ∀ {m : ℕ}, 0 < m →
      let U := fatouComponent f z
      ratIterate f m '' U = U →
      (∀ k : ℕ, 0 < k → k < m → ratIterate f k '' U ≠ U) →
      (∀ a ∈ U, ∀ p : ℕ, HasExactPeriod f a p → ¬ ‖returnMultiplier f a p‖ < 1) →
      ∀ x ∈ U, ∃ a ∈ U, ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun j => ratIterate f (m * n j) x) atTop (𝓝 a)

end YeChenII.ClNoescapeSpec
