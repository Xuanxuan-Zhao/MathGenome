import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.SubharmonicDefinition
import Mathlib.MeasureTheory.Integral.CircleAverage

open Metric D12Complex

namespace Specs.FourVolumeAnalysis.AN04.MeanComparison

def poissonDomination : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℝ}, CircleSubmeanOn U u →
    ∀ {a : ℂ} {R : ℝ}, 0 < R → closedBall a R ⊆ U →
      ∀ z ∈ closedBall a R, u z ≤ diskPoissonExtension a R u z

def circleAverage_le : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℝ}, CircleSubmeanOn U u →
    ∀ {a : ℂ} {r R : ℝ}, 0 ≤ r → r ≤ R → closedBall a R ⊆ U →
      Real.circleAverage u a r ≤ Real.circleAverage u a R

/-- Applies in particular to any compact interval of nonnegative radii
whose closed annulus lies in the domain of continuity. -/
def continuousOn_circleAverage : Prop :=
  ∀ {U : Set ℂ} {u : ℂ → ℝ}, ContinuousOn u U →
    ∀ {a : ℂ} {s : Set ℝ}, (∀ r ∈ s, 0 ≤ r) →
      (∀ r ∈ s, sphere a r ⊆ U) → ContinuousOn (Real.circleAverage u a) s

end Specs.FourVolumeAnalysis.AN04.MeanComparison
