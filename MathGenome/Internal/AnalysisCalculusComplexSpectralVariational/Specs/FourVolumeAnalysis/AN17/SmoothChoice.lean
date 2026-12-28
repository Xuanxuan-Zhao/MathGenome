import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology

namespace Specs.FourVolumeAnalysis.AN17

/-- The domain can in particular be a product of time and space. -/
def smoothApproximation : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (_hK : IsCompact K) (f : E → F) (_hf : ContinuousOn f K)
    {ε : ℝ} (_hε : 0 < ε),
    ∃ (g : E → F) (V : Set E), IsOpen V ∧ K ⊆ V ∧ ContDiffOn ℝ ∞ g V ∧
      ∃ η : ℝ, η < ε ∧ ∀ x ∈ K, dist (g x) (f x) ≤ η

/-- This includes Euclidean volume and arbitrary neighborhoods such as open boxes. -/
def smoothDensity : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (y : E) {U : Set E} (_hU : U ∈ 𝓝 y),
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ (∀ x, 0 ≤ a x) ∧ HasCompactSupport a ∧
      tsupport a ⊆ U ∧ (∫ x, a x ∂μ) = 1

end Specs.FourVolumeAnalysis.AN17
