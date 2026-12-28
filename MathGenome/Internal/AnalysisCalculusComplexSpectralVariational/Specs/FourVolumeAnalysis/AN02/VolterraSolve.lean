import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.SineOperator
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.PrimitiveOperator

open FourVolumeAnalysis.AN02
namespace Specs.FourVolumeAnalysis.AN02

def volterraSolve : Prop :=
  ∀ (V : VolterraSpace →L[ℝ] VolterraSpace), ‖V‖ ≤ 1 →
    ∀ (a : ℝ), |a| < 1 →
      (∀ g : VolterraSpace, ∃! u : VolterraSpace, u = g + a • V (sineOp u)) ∧
      ∀ g g' u v : VolterraSpace, u = g + a • V (sineOp u) →
        v = g' + a • V (sineOp v) → ‖u - v‖ ≤ ‖g - g'‖ / (1 - |a|)

def existsVolterraSolver : Prop :=
  ∃ V : VolterraSpace →L[ℝ] VolterraSpace,
    (∀ (v : VolterraSpace) (f : ℝ → ℝ), (∀ x : unitInterval, f x = v x) →
      ∀ t : unitInterval, V v t = ∫ x in (0 : ℝ)..(t : ℝ), f x) ∧
    ‖V‖ ≤ 1 ∧
    ∀ (a : ℝ), |a| < 1 →
      (∀ g : VolterraSpace, ∃! u : VolterraSpace, u = g + a • V (sineOp u)) ∧
      ∀ g g' u v : VolterraSpace, u = g + a • V (sineOp u) →
        v = g' + a • V (sineOp v) → ‖u - v‖ ≤ ‖g - g'‖ / (1 - |a|)

end Specs.FourVolumeAnalysis.AN02
