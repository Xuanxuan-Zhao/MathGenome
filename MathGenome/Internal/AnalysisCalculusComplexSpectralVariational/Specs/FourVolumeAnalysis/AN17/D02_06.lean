import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Obstacle
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Flux.ObstacleDistribution

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.D02_06.Spec
open FourVolumeAnalysis.AN17.Obstacle.Spec

/-- AN17-D02-06. The spatial dimension is positive as in the slab
Poincaré theorem. Representatives need only be continuous inside Ω. -/
def PoissonObstacle : Prop :=
  ∀ {n : ℕ} (Ω : Opens (Domain (n+1))), Bornology.IsBounded (Ω : Set (Domain (n+1))) →
    ∀ (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ : H1Zero Ω 1),
    (∃! u ∈ feasible Ω Exponent.two ψ, ∀ v ∈ feasible Ω Exponent.two ψ,
      Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v) ∧
    ∀ u ∈ feasible Ω Exponent.two ψ,
      let L : H1Zero Ω 1 →L[ℝ] ℝ := negLaplacian Ω u - f
      let minimal := ∀ v ∈ feasible Ω Exponent.two ψ,
        Flux.dirichletEnergy Ω f u ≤ Flux.dirichletEnergy Ω f v
      (minimal ↔ (∀ φ, (∀ᵐ x ∂domainMeasure Ω, 0 ≤ scalar Ω Exponent.two φ x) →
        0 ≤ L φ) ∧ L (u - ψ) = 0) ∧
      (minimal → ∀ U Ψ : Domain (n+1) → ℝ, ContinuousOn U Ω → ContinuousOn Ψ Ω →
        (scalar Ω Exponent.two u : Domain (n+1) → ℝ) =ᵐ[domainMeasure Ω] U →
        (scalar Ω Exponent.two ψ : Domain (n+1) → ℝ) =ᵐ[domainMeasure Ω] Ψ →
        IsOpen (Flux.obstacleInactiveSet Ω U Ψ) ∧
        ∀ φ : P102.U4.TestSpace ℝ Ω,
          tsupport (φ : Domain (n+1) → ℝ) ⊆ Flux.obstacleInactiveSet Ω U Ψ →
          ∃! v : H1Zero Ω 1, Flux.WeakDivergenceSpec.IsTestClass Ω Exponent.two φ v ∧ L v = 0)

end FourVolumeAnalysis.AN17.D02_06.Spec
