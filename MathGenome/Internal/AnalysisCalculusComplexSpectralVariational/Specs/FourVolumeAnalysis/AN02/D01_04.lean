import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.VolterraSolve
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

open FourVolumeAnalysis.AN02
namespace Specs.FourVolumeAnalysis.AN02

def volterraDependence : Prop :=
  ∃ V : VolterraSpace →L[ℝ] VolterraSpace,
    (∀ (v : VolterraSpace) (f : ℝ → ℝ), (∀ x : unitInterval, f x = v x) →
      ∀ t : unitInterval, V v t = ∫ x in (0 : ℝ)..(t : ℝ), f x) ∧
    ‖V‖ ≤ 1 ∧
    ∀ a : ℝ, |a| < 1 → ∃ S : VolterraSpace → VolterraSpace,
      (∀ g u, u = g + a • V (sineOp u) ↔ u = S g) ∧
      (∀ g h, ‖S g - S h‖ ≤ ‖g - h‖ / (1 - |a|)) ∧
      ContDiff ℝ 1 S ∧
      ∀ g, let T := ContinuousLinearMap.id ℝ VolterraSpace - a • V.comp (cosMultiplier (S g))
           T.IsInvertible ∧ HasFDerivAt S T.inverse g

end Specs.FourVolumeAnalysis.AN02
