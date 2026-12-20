import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.GlobalHyperbolicity
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions

set_option autoImplicit false

namespace Geo0702.Causal

abbrev SameOrientedCurve.{u} :
    Specs.Geo0702.Causal.TimeFunctions.SameOrientedCurveType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.SameOrientedCurve.{u}

abbrev HasFutureCausalExtension.{u} :
    Specs.Geo0702.Causal.TimeFunctions.HasFutureCausalExtensionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.HasFutureCausalExtension.{u}

abbrev HasPastCausalExtension.{u} :
    Specs.Geo0702.Causal.TimeFunctions.HasPastCausalExtensionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.HasPastCausalExtension.{u}

abbrev IsInextendibleFutureCausal.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsInextendibleFutureCausalType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsInextendibleFutureCausal.{u}

abbrev IsTimeFunction.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsTimeFunctionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsTimeFunction.{u}

abbrev HasCauchyRange.{u} :
    Specs.Geo0702.Causal.TimeFunctions.HasCauchyRangeType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.HasCauchyRange.{u}

abbrev IsCauchyTimeFunction.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsCauchyTimeFunctionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsCauchyTimeFunction.{u}

abbrev IsCauchySlice.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsCauchySliceType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsCauchySlice.{u}

abbrev IsTemporalFunction.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsTemporalFunctionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsTemporalFunction.{u}

abbrev IsCauchyTemporalFunction.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsCauchyTemporalFunctionType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsCauchyTemporalFunction.{u}

abbrev HasPastTimelikeOrZeroGradient.{u} :
    Specs.Geo0702.Causal.TimeFunctions.HasPastTimelikeOrZeroGradientType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.HasPastTimelikeOrZeroGradient.{u}

abbrev IsSlabStep.{u} :
    Specs.Geo0702.Causal.TimeFunctions.IsSlabStepType.{u} :=
  @Specs.Geo0702.Causal.TimeFunctions.IsSlabStep.{u}

end Geo0702.Causal
