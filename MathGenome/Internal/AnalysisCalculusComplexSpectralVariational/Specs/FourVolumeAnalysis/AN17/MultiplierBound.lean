import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PenaltyEuler

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.Penalty.Spec
open Obstacle.Spec

def MultiplierEstimate : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ : H1Zero Ω 1) (g : Lp ℝ 2 (domainMeasure Ω)),
    negLaplacian Ω ψ - f = load Ω g →
    ∀ ε : ℝ, 0 < ε → ∀ v, (∀ w, energy Ω f ψ ε v ≤ energy Ω f ψ ε w) →
      (∃ z : H1Zero Ω 1, valueTwo Ω z = violation Ω ψ v ∧
        ε * ‖multiplier Ω ψ ε v‖ ^ 2 = inner ℝ g (valueTwo Ω z) - ‖gradTwo Ω z‖ ^ 2) ∧
      ‖multiplier Ω ψ ε v‖ ≤ ‖Lp.posPart g‖

def MultiplierLimit : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u : H1Zero Ω 1) (g : Lp ℝ 2 (domainMeasure Ω)),
    negLaplacian Ω ψ - f = load Ω g →
    u ∈ feasible Ω Exponent.two ψ →
    (∀ v ∈ feasible Ω Exponent.two ψ,
      Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v) →
    ∀ U : ℝ → H1Zero Ω 1, (∀ ε, 0 < ε → ∀ v, energy Ω f ψ ε (U ε) ≤ energy Ω f ψ ε v) →
    ∃ l : Lp ℝ 2 (domainMeasure Ω), load Ω l = negLaplacian Ω u - f ∧
      (∀ r, load Ω r = negLaplacian Ω u - f → r = l) ∧
      (∀ᵐ x ∂domainMeasure Ω, 0 ≤ l x) ∧ ‖l‖ ≤ ‖Lp.posPart g‖ ∧
      ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ L : Lp ℝ 2 (domainMeasure Ω) →L[ℝ] ℝ,
          Tendsto (fun n => L (multiplier Ω ψ (a (k n)) (U (a (k n))))) atTop (𝓝 (L l))

end FourVolumeAnalysis.AN17.Penalty.Spec
