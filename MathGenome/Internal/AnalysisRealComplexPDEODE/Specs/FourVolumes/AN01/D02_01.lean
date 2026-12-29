import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D02_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

namespace Specs.FourVolumes.AN01.D02_01
open D02_10

def continuous_bv_integral : Prop :=
  ∀ {a b : ℝ} (h : a < b) (f F : ℝ → ℝ), ContinuousOn f (Set.Icc a b) → BVValue F a b →
    ∃ I : ℝ, refinementValue h f F I ∧ meshValue h f F I ∧
      |I| ≤ sSup ((fun x => |f x|) '' Set.Icc a b) * (variationValue F a b).toReal ∧
      ∀ J : ℝ, refinementValue h f F J ∨ meshValue h f F J → J = I

end Specs.FourVolumes.AN01.D02_01
