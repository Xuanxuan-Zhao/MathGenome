import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Fields
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17.StrongIntegralSpecs

def integral_tendsto_of_strong : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p C : ℝ} {f : Gradient m d → ℝ}
    {Zs : ℕ → GradientLp μ p m d} {Z : GradientLp μ p m d},
    1 < p → Continuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p)) →
    Tendsto (fun j => ‖Zs j - Z‖) atTop (𝓝 0) →
    (∀ Y : GradientLp μ p m d, Integrable (fun x => f (Y x)) μ) ∧
    Tendsto (fun j => ∫ x, f (Zs j x) ∂μ) atTop (𝓝 (∫ x, f (Z x) ∂μ))

def integral_limsup_le_of_strong : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p C : ℝ} {f : Gradient m d → ℝ}
    {Zs : ℕ → GradientLp μ p m d} {Z : GradientLp μ p m d},
    1 < p → UpperSemicontinuous f → (∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p)) →
    Tendsto (fun j => ‖Zs j - Z‖) atTop (𝓝 0) →
    (∀ Y : GradientLp μ p m d, Integrable (fun x => f (Y x)) μ) ∧
    limsup (fun j => ∫ x, f (Zs j x) ∂μ) atTop ≤ ∫ x, f (Z x) ∂μ

end FourVolumeAnalysis.AN17.StrongIntegralSpecs
