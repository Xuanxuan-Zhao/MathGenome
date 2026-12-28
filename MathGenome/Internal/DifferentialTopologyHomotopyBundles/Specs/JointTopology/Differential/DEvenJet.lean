import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Sqrt

open Set
open scoped ContDiff
namespace JointTopology.EvenJet.Contracts

/-- A symmetric open rectangle can be taken around any compact parameter
interval times zero. Division is asserted on the whole rectangle. -/
def oddDivision : Prop :=
  ∀ (a b r : ℝ), 0 < r → ∀ f : ℝ × ℝ → ℝ,
    ContDiffOn ℝ ∞ f (Ioo a b ×ˢ Ioo (-r) r) →
    (∀ s ∈ Ioo a b, ∀ v ∈ Ioo (-r) r, f (s,-v) = -f (s,v)) →
    ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo a b ×ˢ Ioo (-r) r) ∧
      ∀ s ∈ Ioo a b, ∀ v ∈ Ioo (-r) r,
        g (s,-v) = g (s,v) ∧ f (s,v) = v * g (s,v)

/-- Joint smoothness within the half-open rectangle includes all mixed
derivatives up to its lower face. -/
def evenSqrt : Prop :=
  ∀ (a b r : ℝ), 0 < r → ∀ f : ℝ × ℝ → ℝ,
    ContDiffOn ℝ ∞ f (Ioo a b ×ˢ Ioo (-r) r) →
    (∀ s ∈ Ioo a b, ∀ v ∈ Ioo (-r) r, f (s,-v) = f (s,v)) →
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (p.1, Real.sqrt p.2))
      (Ioo a b ×ˢ Ico 0 (r^2))

end JointTopology.EvenJet.Contracts
