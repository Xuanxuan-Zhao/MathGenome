import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenaltyEuler

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.Penalty.Spec
open Obstacle.Spec

def PenaltyLimit : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u : H1Zero Ω 1),
    u ∈ feasible Ω Exponent.two ψ →
    (∀ v ∈ feasible Ω Exponent.two ψ,
      Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v) →
    ∀ U : ℝ → H1Zero Ω 1, (∀ ε, 0 < ε → ∀ v, energy Ω f ψ ε (U ε) ≤ energy Ω f ψ ε v) →
    (∃ C : ℝ, 0 < C ∧ ∀ ε, 0 < ε →
      ‖U ε‖ ≤ C ∧ ‖violation Ω ψ (U ε)‖ ^ 2 ≤ C * ε) ∧
    Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 u) ∧
    Tendsto (fun ε => load Ω (multiplier Ω ψ ε (U ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (negLaplacian Ω u - f))

end FourVolumeAnalysis.AN17.Penalty.Spec
