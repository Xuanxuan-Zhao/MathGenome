import MathGenome.Internal.RealAnalysis.Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned

open MeasureTheory D11.Ch14.ScalarInterfaces
open Specs.D11.Ch14.ExtendedSignedVariant Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned
open scoped ENNReal
universe u

/-- R057-D11-180. Local uniqueness on a measurable set of finite variation. -/
def Specs.NotesR057.D11.U180.density_indicator_ae_eq : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (a : ExtendedSignedMeasure X)
    (f g : X → ℝ), Density μ a f → Density μ a g →
    ∀ E : Set X, MeasurableSet E → variation_value a E < ⊤ →
      E.indicator f =ᵐ[μ] E.indicator g
