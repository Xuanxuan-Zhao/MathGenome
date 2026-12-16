import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcInjection
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.EntropyEquality

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.ArcRateSpec

open ArcSpec ProcessSpec

/-- Splitting an arbitrary word gives the sum of the two projected entropy bounds. -/
def arcWordEntropySubadditiveStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (m n : ℕ)
    (μ : ProbabilityMeasure (Fin (m + n) → Circle)),
    arcWordEntropy α μ ≤
      arcWordEntropy α (μ.map (fun x (i : Fin m) => x (Fin.castAdd n i))) +
      arcWordEntropy α (μ.map (fun x (i : Fin n) => x (Fin.natAdd m i)))

def arcBlockEntropySubadditiveStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (μ : ProcessLaw Circle), Stationary μ →
    ∀ m n : ℕ, arcBlockEntropy α μ (m + n) ≤
      arcBlockEntropy α μ m + arcBlockEntropy α μ n

def arcBlockEntropyLimitStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (μ : ProcessLaw Circle), Stationary μ →
    Tendsto (fun m : ℕ => arcBlockEntropy α μ m / (m : ℝ)) atTop
      (𝓝 (arcEntropyRate α μ))

def arcEntropyRateBoundsStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (μ : ProcessLaw Circle), Stationary μ →
    0 ≤ arcEntropyRate α μ ∧ arcEntropyRate α μ ≤ arcEntropy α (marginal 0 μ) ∧
      arcEntropy α (marginal 0 μ) ≤ 1

def arcEntropyRateIidStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ ν : ProbabilityMeasure Circle,
    arcEntropyRate α (iid ν) = arcEntropy α ν

/-- The upper bound is attained exactly by the iid law with the same one-site law. -/
def arcEntropyRateEqIffStatement : Prop :=
  ∀ α : ℝ, IsArcLength α → ∀ (μ : ProcessLaw Circle), Stationary μ →
    (arcEntropyRate α μ = arcEntropy α (marginal 0 μ) ↔ μ = iid (marginal 0 μ))

end ShiftLimits.ArcRateSpec
