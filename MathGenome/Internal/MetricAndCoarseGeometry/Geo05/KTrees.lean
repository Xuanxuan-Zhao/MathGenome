import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTreeSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KTrees

/-! Real trees satisfy CAT(0) comparison. -/

namespace Geo05

universe u

/-- Every real tree is CAT(0), including the vacuous empty case. -/
theorem cat_zero_of_isRealTree {X : Type u} [MetricSpace X] (h : IsRealTree X) :
    CAT 0 X := by
  by_cases hne : Nonempty X
  · let _ : Nonempty X := hne
    exact ((KFlatBridge.cat0_iff X).mp (isMetricTree_of_isRealTree h).cat0).2
  · refine ⟨fun x _ _ => (hne ⟨x⟩).elim, fun T _ => (hne ⟨T.v 0⟩).elim⟩

end Geo05
