import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_08

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Penalty.Spec
open Obstacle.Spec

/-- AN17-D02-09. The residual has an L² representative with the stated
bounds and both almost-everywhere identities. -/
def ContactForce : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u : H1Zero Ω 1) (g : Lp ℝ 2 (domainMeasure Ω)),
    negLaplacian Ω ψ - f = load Ω g →
    u ∈ feasible Ω Exponent.two ψ →
    (∀ v ∈ feasible Ω Exponent.two ψ,
      Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v) →
    ∃ l : Lp ℝ 2 (domainMeasure Ω), load Ω l = negLaplacian Ω u - f ∧
      ∀ᵐ x ∂domainMeasure Ω, 0 ≤ l x ∧ l x ≤ max (g x) 0 ∧
        (valueTwo Ω u x = valueTwo Ω ψ x → l x = g x) ∧
        (valueTwo Ω ψ x < valueTwo Ω u x → l x = 0)

end FourVolumeAnalysis.AN17.Penalty.Spec
