import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PowerFlux
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Obstacle

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev VariationalNotes.Flux
open VariationalNotes.Flux.WeakDivergenceSpec
namespace FourVolumeAnalysis.AN17
open Obstacle.Spec

/-- AN17-D02-07 on a bounded open subset of positive-dimensional Euclidean space.
The two uniqueness clauses quantify independently over all feasible competitors. -/
def Spec.nonlinearDirichletObstacle : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (p : Exponent), 1 < p.real →
    ∀ (f : X Ω p →L[ℝ] ℝ) (ψ : X Ω p),
    let K := feasible Ω p ψ
    let J := fun v => PowerFlux.functional Ω p v - f v
    ∃ A : X Ω p → X Ω p →L[ℝ] ℝ,
      (∀ w h, A w h = ∫ x, inner ℝ (PowerWeakEquationSpecs.B p.real
        (gradientMap Ω p w x)) (gradientMap Ω p h x) ∂domainMeasure Ω) ∧
      ∃ u ∈ K,
        (∀ v ∈ K, f (v - u) ≤ A u (v - u)) ∧
        (∀ w ∈ K, (∀ v ∈ K, f (v - w) ≤ A w (v - w)) → w = u) ∧
        (∀ v ∈ K, J u ≤ J v) ∧
        (∀ w ∈ K, (∀ v ∈ K, J w ≤ J v) → w = u) ∧
        (∀ φ, (∀ᵐ x ∂domainMeasure Ω, 0 ≤ scalar Ω p φ x) → 0 ≤ (A u - f) φ) ∧
        (A u - f) (u - ψ) = 0

end FourVolumeAnalysis.AN17
