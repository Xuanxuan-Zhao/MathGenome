import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedData
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

open MeasureTheory

namespace Specs.FourVolumes.AN01

def signedIntegral_eqType : Prop :=
  ∀ (ν : SignedMeasure ℝ) (f : ℝ → ℝ), Integrable f ν.totalVariation →
    (∫ᵛ x, f x ∂•ν) = (∫ x, f x ∂ν.toJordanDecomposition.posPart) -
      ∫ x, f x ∂ν.toJordanDecomposition.negPart

def abs_signedIntegral_leType : Prop :=
  ∀ (ν : SignedMeasure ℝ) (f : ℝ → ℝ), Integrable f ν.totalVariation →
    |∫ᵛ x, f x ∂•ν| ≤ ∫ x, |f x| ∂ν.totalVariation

def signedIntegral_indicatorType : Prop :=
  ∀ (ν : SignedMeasure ℝ) (f : ℝ → ℝ) (s : Set ℝ), MeasurableSet s →
    (∫ᵛ x, s.indicator f x ∂•ν) = ∫ᵛ x, f x ∂•(ν.restrict s)

def signedSetIntegral_eqType : Prop :=
  ∀ (ν : SignedMeasure ℝ) (f : ℝ → ℝ) (s : Set ℝ), MeasurableSet s →
    IntegrableOn f s ν.totalVariation →
    (∫ᵛ x in s, f x ∂•ν) = (∫ x in s, f x ∂ν.toJordanDecomposition.posPart) -
      ∫ x in s, f x ∂ν.toJordanDecomposition.negPart

end Specs.FourVolumes.AN01
