import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
namespace JointExpansions.AN15

/-- One closed monotonicity interval. Its exact low set and the two
strict tails are intervals, possibly empty or singletons. -/
def SublevelBlock (g : ℝ → ℝ) (α L a b : ℝ) : Prop :=
  (MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)) ∧
  OrdConnected (Icc a b ∩ g ⁻¹' Iio (-α)) ∧
  OrdConnected (Icc a b ∩ g ⁻¹' Ioi α) ∧
  OrdConnected (Icc a b ∩ g ⁻¹' Icc (-α) α) ∧
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x| ≤ α → |g y| ≤ α → y - x ≤ L

/-- At most n consecutive blocks sharing only endpoints. Each contributes
one low interval and at most two monotone intervals above the threshold. -/
def SublevelPartition (g : ℝ → ℝ) (α L : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, _, _ => False
  | n+1, a, b => SublevelBlock g α L a b ∨
    ∃ c ∈ Ioo a b, SublevelBlock g α L a c ∧ SublevelPartition g α L n c b

def SublevelStatement : Prop :=
  ∀ (g : ℝ → ℝ) (A B σ α : ℝ) (k : ℕ), 0 < k → 0 < σ → 0 < α →
  ContDiffOn ℝ k g (Icc A B) →
  (∀ x ∈ Icc A B, σ ≤ |iteratedDerivWithin k g (Icc A B) x|) →
  SublevelPartition g α (2 * k * (α / σ) ^ (1 / (k : ℝ))) k A B

end JointExpansions.AN15
