import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

/-! Public EQ01 spatial conventions. These abbreviations preserve the
P201 instances and the shared predicates used in downstream Specs. -/
noncomputable section
namespace FourVolumes.EQ01.Spatial

abbrev Space : Spec.SpaceType := @Spec.Space
abbrev Domain : Spec.DomainType := @Spec.Domain
abbrev MultiIndex : Spec.MultiIndexType := @Spec.MultiIndex
abbrev multiPartial : Spec.multiPartialType := @Spec.multiPartial
abbrev gradient : Spec.gradientType := @Spec.gradient
abbrev laplacian : Spec.laplacianType := @Spec.laplacian
abbrev spatialMeasure : Spec.spatialMeasureType := @Spec.spatialMeasure
abbrev domainMeasure : Spec.domainMeasureType := @Spec.domainMeasure
abbrev Lp : Spec.LpType := @Spec.Lp
abbrev Test : Spec.TestType := @Spec.Test
abbrev Distribution : Spec.DistributionType := @Spec.Distribution
abbrev W : Spec.WType := @Spec.W
abbrev H : Spec.HType := @Spec.H
abbrev H10 : Spec.H10Type := @Spec.H10
abbrev Hminus1 : Spec.Hminus1Type := @Spec.Hminus1
abbrev boundaryMeasure : Spec.boundaryMeasureType := @Spec.boundaryMeasure
abbrev CompactlyContained : Spec.CompactlyContainedType := @Spec.CompactlyContained
abbrev MemW : Spec.MemWType := @Spec.MemW
abbrev MemWLoc : Spec.MemWLocType := @Spec.MemWLoc
abbrev MemWComponents : Spec.MemWComponentsType := @Spec.MemWComponents
abbrev MemWLocComponents : Spec.MemWLocComponentsType := @Spec.MemWLocComponents
abbrev MemH : Spec.MemHType := @Spec.MemH
abbrev MemHLoc : Spec.MemHLocType := @Spec.MemHLoc
abbrev MemHComponents : Spec.MemHComponentsType := @Spec.MemHComponents
abbrev MemHLocComponents : Spec.MemHLocComponentsType := @Spec.MemHLocComponents
abbrev CkUpToBoundary : Spec.CkUpToBoundaryType := @Spec.CkUpToBoundary
abbrev CkUpToBoundaryComponents : Spec.CkUpToBoundaryComponentsType := @Spec.CkUpToBoundaryComponents
abbrev InitialTimeTest : Spec.InitialTimeTestType := @Spec.InitialTimeTest
abbrev InitialScalarTest : Spec.InitialScalarTestType := @Spec.InitialScalarTest
abbrev InitialSpaceTimeTest : Spec.InitialSpaceTimeTestType := @Spec.InitialSpaceTimeTest

end FourVolumes.EQ01.Spatial
