import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Bundles

namespace JointTopology.Bundles.BSmoothPrincipal
noncomputable section

abbrev SmoothPrincipalBundle : SmoothExpected.SmoothPrincipalBundleType := @SmoothData.SmoothPrincipalBundle
abbrev SmoothPrincipalSection : SmoothExpected.SmoothPrincipalSectionType := @SmoothData.SmoothPrincipalSection
abbrev SmoothPrincipalIso : SmoothExpected.SmoothPrincipalIsoType := @SmoothData.SmoothPrincipalIso
abbrev SmoothPrincipalMap : SmoothExpected.SmoothPrincipalMapType := @SmoothData.SmoothPrincipalMap
abbrev SmoothMetric : SmoothExpected.SmoothMetricType := @SmoothData.SmoothMetric
abbrev SmoothComplexStructure : SmoothExpected.SmoothComplexStructureType := @SmoothData.SmoothComplexStructure
abbrev SmoothHermitianMetric : SmoothExpected.SmoothHermitianMetricType := @SmoothData.SmoothHermitianMetric
abbrev mulISection : SmoothExpected.mulISectionType := @SmoothData.mulISection

/-- Each overlap map of the real bundle intertwines the standard complex operators. -/
theorem complexTransitions.{u,v,w} : SmoothExpected.complexTransitionsType.{u,v,w} :=
  @Geo0702.complexTransitions.{u,v,w}

end
end JointTopology.Bundles.BSmoothPrincipal
