import MathGenome.Internal.RealAnalysis.Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned

open MeasureTheory D11.Ch14.ScalarInterfaces
open Specs.D11.Ch14.ExtendedSignedVariant Specs.D11.Ch15.LebesgueRNSigmaFiniteSigned
universe u

/-- R057-D11-180. Uniqueness for given densities with arbitrary reference measure. -/
def Specs.NotesR057.D11.U180.density_unique : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (a : ExtendedSignedMeasure X) [SigmaFinite (variation_value a)] (f g : X → ℝ),
    Density μ a f → Density μ a g → f =ᵐ[μ] g
