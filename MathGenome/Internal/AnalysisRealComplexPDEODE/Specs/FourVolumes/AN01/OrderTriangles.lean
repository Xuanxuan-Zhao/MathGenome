import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedIntegral
import Mathlib.MeasureTheory.VectorMeasure.Prod

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def orderIndicators_integrableType : Prop :=
  ∀ μ ν : SignedMeasure ℝ,
    Integrable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun _ => (1 : ℝ)))
      (μ.variation.prod ν.variation) ∧
    Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)))
      (μ.variation.prod ν.variation)

def orderTrianglesType : Prop :=
  ∀ (μ ν : SignedMeasure ℝ) (a b : ℝ),
    μ.totalVariation (Ioc a b)ᶜ = 0 → ν.totalVariation (Ioc a b)ᶜ = 0 →
    (∫ᵛ t, μ (Ioc a t) ∂•ν) + (∫ᵛ t, ν (Ioc a t) ∂•μ) =
      μ (Ioc a b) * ν (Ioc a b) + (∫ᵛ t, μ {t} ∂•ν)

end Specs.FourVolumes.AN01
