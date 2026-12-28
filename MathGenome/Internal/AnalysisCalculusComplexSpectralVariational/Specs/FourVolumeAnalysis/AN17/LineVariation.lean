import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Fields
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Set
namespace FourVolumeAnalysis.AN17

/-- The two partial differentials act on the state and matrix directions separately. -/
def LineVariationSpecs.lineVariation : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m d : ℕ}
    {F : Integrand Ω m d} {u φ : Ω → State m} {A B : Ω → Gradient m d}
    {M : Ω → ℝ} {r : ℝ},
    (∀ s C, AEMeasurable (fun x => F x s C) μ) →
    (∀ᵐ x ∂μ, ContDiff ℝ 1 (fun z : State m × Gradient m d => F x z.1 z.2)) →
    AEMeasurable u μ → AEMeasurable φ μ → AEMeasurable A μ → AEMeasurable B μ →
    Integrable (fun x => F x (u x) (A x)) μ → Integrable M μ → 0 < r →
    let f := fun (t : ℝ) x => F x (u x + t • φ x) (A x + t • B x)
    let D := fun x => fderiv ℝ (fun z : State m × Gradient m d => F x z.1 z.2) (u x, A x)
    let g := fun x => D x (φ x, 0) + D x (0, B x)
    (∀ᵐ x ∂μ, ∀ t ∈ Ioo (-r) r, |deriv (fun s => f s x) t| ≤ M x) →
    (∀ t ∈ Ioo (-r) r, Integrable (f t) μ) ∧ Integrable g μ ∧
      HasDerivAt (fun t => ∫ x, f t x ∂μ) (∫ x, g x ∂μ) 0

end FourVolumeAnalysis.AN17
