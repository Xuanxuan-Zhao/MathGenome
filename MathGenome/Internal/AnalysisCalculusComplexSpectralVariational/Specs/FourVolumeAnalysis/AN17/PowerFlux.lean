import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Flux.PowerWeakEquation

noncomputable section
open MeasureTheory TopologicalSpace Set VariationalNotes.Sobolev VariationalNotes.Flux
open VariationalNotes.Flux.WeakDivergenceSpec
namespace FourVolumeAnalysis.AN17.PowerFlux

def functional {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (u : X Ω p) : ℝ :=
  ∫ x, PowerEnergySpecs.energy p.real (gradientMap Ω p u x) ∂domainMeasure Ω

def Spec.Statement : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent), 1 < p.real →
    Continuous (PowerWeakEquationSpecs.B (d := d) p.real) ∧
    (∀ u : X Ω p, Integrable (fun x => PowerEnergySpecs.energy p.real
      (gradientMap Ω p u x)) (domainMeasure Ω)) ∧
    ConvexOn ℝ univ (functional Ω p) ∧
    ∃ A : X Ω p → X Ω p →L[ℝ] ℝ,
      (∀ u h, let g := fun x => inner ℝ (PowerWeakEquationSpecs.B p.real
          (gradientMap Ω p u x)) (gradientMap Ω p h x)
        Integrable g (domainMeasure Ω) ∧ A u h = ∫ x, g x ∂domainMeasure Ω) ∧
      (∀ u h, |A u h| ≤ ‖gradientMap Ω p u‖ ^ (p.real - 1) * ‖gradientMap Ω p h‖) ∧
      (∀ u, ‖A u‖ ≤ ‖gradientMap Ω p u‖ ^ (p.real - 1)) ∧
      (∀ s, Bornology.IsBounded s → Bornology.IsBounded (A '' s)) ∧
      (∀ u w z, Continuous fun t : ℝ => A (u + t • w) z) ∧
      (∀ u h, HasDerivAt (fun t : ℝ => functional Ω p (u + t • h)) (A u h) 0)

end FourVolumeAnalysis.AN17.PowerFlux
