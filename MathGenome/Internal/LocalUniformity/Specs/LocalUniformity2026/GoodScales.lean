import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace LocalUniformity.GoodScalesSpec

open Filter
open scoped BigOperators Topology
noncomputable section

open Classical

/-- The normalized prime counts on positive dyadic scales have a logarithmic lower bound. -/
def dyadicPrimeMassLowerBound : Prop :=
  ∃ K : ℝ, ∀ T : ℕ, 1 ≤ T →
    Real.log (T : ℝ) - K ≤
      ∑ t ∈ Finset.Icc 1 T, (primeBandCount (2 ^ t) : ℝ) / (2 : ℝ) ^ t

/-- The dyadic scales satisfying the prime-mass condition carry divergent total mass. -/
def admissiblePrimeMassDiverges : Prop :=
  Tendsto (fun T : ℕ =>
    ∑ t ∈ (Finset.Icc 1 T).filter (fun t => PrimeBandAdmissible (2 ^ t)),
      (primeBandCount (2 ^ t) : ℝ) / (2 : ℝ) ^ t) atTop atTop

/-- A nonnegative summable information cost has a subsequence of admissible
positive dyadic scales on which its ratio to the prime count tends to zero. -/
def selectAdmissibleScales : Prop :=
  ∀ I : ℕ → ℝ, (∀ t, 1 ≤ t → 0 ≤ I t) →
    Summable (fun t : ℕ => I (t + 1) / (2 : ℝ) ^ (t + 1)) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 1 ≤ s n ∧ PrimeBandAdmissible (2 ^ s n)) ∧
      Tendsto (fun n => I (s n) / (primeBandCount (2 ^ s n) : ℝ)) atTop (𝓝 0)

end

end LocalUniformity.GoodScalesSpec
