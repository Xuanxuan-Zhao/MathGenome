import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Conditioning
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondLimit
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondJensen
import Batteries.Tactic.OpenPrivate

open MeasureTheory

namespace ShiftLimits.Classical.Conditioning

theorem closedL2 : Specs.ClosedL2 :=
  OrdinaryV89.ApCondition.closedL2

theorem projection : Specs.Projection :=
  OrdinaryV89.ApCondition.projection

theorem indicatorIntegral : Specs.IndicatorIntegral :=
  OrdinaryV89.ApCondition.indicatorIntegral

theorem uniqueness : Specs.Uniqueness :=
  OrdinaryV89.ApCondition.uniqueness

theorem linearity : Specs.Linearity :=
  OrdinaryV89.ApCondition.linearity

theorem monotonicity : Specs.Monotonicity :=
  OrdinaryV89.ApCondition.monotonicity

theorem tower : Specs.Tower :=
  OrdinaryV89.ApCondition.tower

theorem towerOfCoarser : Specs.TowerOfCoarser := by
  intro Ω 𝕜 mΩ _ μ _ m n hmn hn Y _
  rw [condExp_of_stronglyMeasurable hn (stronglyMeasurable_condExp.mono hmn)
    integrable_condExp]

theorem pullOut : Specs.PullOut :=
  OrdinaryV89.ApCondition.pullOut

theorem normBound : Specs.NormBound :=
  OrdinaryV89.ApCondition.normBound

theorem l1Contraction : Specs.L1Contraction :=
  OrdinaryV89.ApCondition.l1Contraction

theorem truncationExtension : Specs.TruncationExtension :=
  OrdinaryV89.ApCondition.truncationExtension

open private equalityAtBound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCondJensen

theorem equalityAtEndpoint : Specs.EqualityAtEndpoint := by
  intro Ω mΩ μ _ m hm φ X hX hφX c hc
  exact @equalityAtBound Ω mΩ μ _ m φ X hm hX hφX c hc

theorem conditionalJensen : Specs.ConditionalJensen :=
  OrdinaryV89.ApCondJensen.conditionalJensen

theorem l2Closure : Specs.L2Closure :=
  OrdinaryV89.ApCondLimit.l2Closure

theorem l2Convergence : Specs.L2Convergence :=
  OrdinaryV89.ApCondLimit.l2Convergence

theorem l1Convergence : Specs.L1Convergence :=
  OrdinaryV89.ApCondLimit.l1Convergence

end ShiftLimits.Classical.Conditioning
