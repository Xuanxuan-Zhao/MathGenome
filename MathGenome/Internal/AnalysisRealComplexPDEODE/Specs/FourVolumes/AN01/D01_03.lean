import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def bv_differentiationType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b →
    (∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt F (deriv F x) x) ∧
    IntegrableOn (deriv F) (Icc a b) ∧
    (∫ x in a..b, |deriv F x|) ≤ (variationValue F a b).toReal

def monotone_deriv_nonnegType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → MonotoneOn F (Icc a b) →
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ deriv F x

end Specs.FourVolumes.AN01
