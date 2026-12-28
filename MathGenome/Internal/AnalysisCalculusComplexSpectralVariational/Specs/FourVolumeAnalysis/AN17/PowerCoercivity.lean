import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PowerFlux

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev VariationalNotes.Flux
open VariationalNotes.Flux.WeakDivergenceSpec
namespace FourVolumeAnalysis.AN17.PowerCoercivity

def Spec.Statement : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (p : Exponent), 1 < p.real →
    ∀ A : X Ω p → X Ω p →L[ℝ] ℝ,
    (∀ u h, A u h = ∫ x, inner ℝ (PowerWeakEquationSpecs.B p.real
      (gradientMap Ω p u x)) (gradientMap Ω p h x) ∂domainMeasure Ω) →
    (∀ u v, u ≠ v → 0 < (A u - A v) (u - v)) ∧
    (∀ u ψ, ‖gradientMap Ω p u‖ ^ p.real -
      ‖gradientMap Ω p u‖ ^ (p.real - 1) * ‖gradientMap Ω p ψ‖ ≤ A u (u - ψ)) ∧
    (∀ ψ : X Ω p, ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ u : X Ω p,
      R ≤ ‖u - ψ‖ → M < A u (u - ψ) / ‖u - ψ‖)

end FourVolumeAnalysis.AN17.PowerCoercivity
