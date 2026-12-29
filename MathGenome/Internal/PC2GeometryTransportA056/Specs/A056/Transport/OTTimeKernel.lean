import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace A056.OTTimeKernelSpec

/-- The ambient kernel agrees pointwise on the time domain, including endpoints. -/
def extension : Prop :=
  ∀ {n : ℕ} {D : Set ℝ}, MeasurableSet D →
    ∀ μ : D → ProbabilityMeasure (E n), Continuous μ →
      (∀ s : Set (E n), MeasurableSet s → Measurable (fun t => (μ t : Measure (E n)) s)) ∧
      ∃ K : Kernel ℝ (E n), IsMarkovKernel K ∧
        ∀ t : D, K t = (μ t : Measure (E n))

/-- Identities for the space-time measure formed from any such extension. -/
def formulas {n : ℕ} (K : Kernel ℝ (E n)) (a b : ℝ) : Prop :=
  let dt : Measure ℝ := volume.restrict (Icc a b)
  let M := Measure.compProd dt K
  (∀ f : ℝ × E n → ℝ≥0∞, Measurable f →
    (∫⁻ z, f z ∂M) = ∫⁻ t, ∫⁻ x, f (t,x) ∂K t ∂dt) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × E n → V), Integrable f M →
    (∀ᵐ t ∂dt, Integrable (fun x => f (t,x)) (K t)) ∧
    (∫ z, f z ∂M) = ∫ t, ∫ x, f (t,x) ∂K t ∂dt) ∧
  (∀ p : ℝ × E n → Prop, (∀ᵐ z ∂M, p z) → ∀ᵐ t ∂dt, ∀ᵐ x ∂K t, p (t,x))

def fubini : Prop :=
  ∀ {n : ℕ} (K : Kernel ℝ (E n)) [IsMarkovKernel K] (a b : ℝ), formulas K a b

def positiveTime : Prop :=
  ∀ {n : ℕ} (μ : Ioi (0 : ℝ) → ProbabilityMeasure (E n)), Continuous μ →
    ∃ K : Kernel ℝ (E n), IsMarkovKernel K ∧
      (∀ t : Ioi (0 : ℝ), K t = (μ t : Measure (E n))) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b → formulas K a b

end A056.OTTimeKernelSpec
