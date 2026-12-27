import MathGenome.Internal.RealAnalysis.D11.Ch20.LocalNullEndpointRepresentative

open MeasureTheory D11.Ch20.LocalNullEndpointRepresentative
open scoped ENNReal
universe u
namespace Specs.JointAnalysis.AN03.SliceFunctional

def extension : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : Set X) (hE : MeasurableSet E),
    Isometry (extendZero (𝕜 := ℝ) μ E hE) ∧
    ∀ f : Lp ℝ 1 (μ.restrict E),
      extendZero μ E hE f =ᵐ[μ] E.indicator (f : X → ℝ)

def traceClasses : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (E : Set X), MeasurableSet E →
    ∀ f : Lp ℝ 1 (μ.comap (Subtype.val : E → X)),
      ∃ F : Lp ℝ 1 (μ.restrict E), ‖F‖ = ‖f‖ ∧
        (fun x : E => F x.val) =ᵐ[μ.comap (Subtype.val : E → X)] f

def slices : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (Λ : Lp ℝ 1 μ →L[ℝ] ℝ),
    ∃ g : Set X → X → ℝ,
      (∀ E (hE : MeasurableSet E), μ E < ∞ →
        Measurable (g E) ∧ (∀ x, ‖g E x‖ ≤ ‖Λ‖) ∧
        ∀ f : Lp ℝ 1 (μ.restrict E),
          Integrable (fun x => f x * g E x) (μ.restrict E) ∧
          Λ (extendZero μ E hE f) = ∫ x in E, f x * g E x ∂μ) ∧
      ∀ E F, MeasurableSet E → μ E < ∞ → MeasurableSet F → μ F < ∞ →
        g E =ᵐ[μ.restrict (E ∩ F)] g F

end Specs.JointAnalysis.AN03.SliceFunctional
