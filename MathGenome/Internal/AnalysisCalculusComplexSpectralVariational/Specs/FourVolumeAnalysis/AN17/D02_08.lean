import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenaltyLimit

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Penalty.Spec
open Obstacle.Spec

/-- AN17-D02-08. Euler includes unique attainment for every positive parameter.
PenaltyLimit gives both strong limits along the full right-hand filter. -/
def QuadraticPenalty : Prop :=
  Euler ∧ PenaltyLimit ∧
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u : H1Zero Ω 1) (g : Lp ℝ 2 (domainMeasure Ω)),
    negLaplacian Ω ψ - f = load Ω g →
    u ∈ feasible Ω Exponent.two ψ →
    (∀ v ∈ feasible Ω Exponent.two ψ,
      Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v) →
    ∀ U : ℝ → H1Zero Ω 1, (∀ ε, 0 < ε → ∀ v, energy Ω f ψ ε (U ε) ≤ energy Ω f ψ ε v) →
    ∃ l : Lp ℝ 2 (domainMeasure Ω), load Ω l = negLaplacian Ω u - f ∧
      ‖l‖ ≤ ‖Lp.posPart g‖ ∧
      ∀ ε : ℝ, 0 < ε →
        ‖multiplier Ω ψ ε (U ε)‖ ≤ ‖Lp.posPart g‖ ∧
        ‖gradTwo Ω (U ε - u)‖ ≤ (1 / 2 : ℝ) * Real.sqrt ε * ‖Lp.posPart g‖

end FourVolumeAnalysis.AN17.Penalty.Spec
