import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_03
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def compactDensityType : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → RightContinuousOnValue F a b →
    ∀ h : ℝ → ℝ, IntegrableOn h (Icc a b) →
    (∀ x ∈ Icc a b, F x = F a + ∫ t in a..x, h t) →
    let m := volume.restrict (Icc a b)
    dFValue F a b = m.withDensityᵥ h ∧
    (dFValue F a b).totalVariation = m.withDensity (fun x => ENNReal.ofReal |h x|) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      (∫ᵛ x, f x ∂•(dFValue F a b)) = ∫ t in a..b, f t * h t

end Specs.FourVolumes.AN01
