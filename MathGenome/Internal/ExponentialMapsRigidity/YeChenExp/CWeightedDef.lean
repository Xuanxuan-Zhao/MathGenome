import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWeightedDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenExp

abbrev ell : Specs.YeChenExp.CWeightedDef.ell_type :=
  Specs.YeChenExp.CWeightedDef.ell

abbrev greenWeightedDensity : Specs.YeChenExp.CWeightedDef.greenWeightedDensity_type :=
  Specs.YeChenExp.CWeightedDef.greenWeightedDensity

abbrev greenWeightedArea : Specs.YeChenExp.CWeightedDef.greenWeightedArea_type :=
  Specs.YeChenExp.CWeightedDef.greenWeightedArea

theorem greenWeightedArea_apply : Specs.YeChenExp.CWeightedDef.greenWeightedArea_apply_type := by
  intro U x p s hU
  have hPunctured : MeasurableSet (U \ {x}) := hU.measurableSet.diff (measurableSet_singleton x)
  change (planeArea.withDensity ((U \ {x}).indicator _)) s = _
  rw [withDensity_apply', lintegral_indicator hPunctured, Measure.restrict_restrict hPunctured,
    inter_comm (U \ {x}) s]

theorem greenWeightedArea_pole : Specs.YeChenExp.CWeightedDef.greenWeightedArea_pole_type := by
  intro U x p
  exact withDensity_absolutelyContinuous planeArea (greenWeightedDensity U x p)
    (measure_singleton x)

end YeChenExp
