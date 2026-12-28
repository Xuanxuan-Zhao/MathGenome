import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLie

namespace JointTopology.Bundles.BLie
open SmoothManifolds
noncomputable section

abbrev LieStructure : Contracts.LieStructureType := @Bundles.LieStructure

theorem underlyingGroup : Contracts.underlyingGroupType := by
  intro n G t g S A
  exact {
    continuous_mul := continuous_iff_continuousAt.mpr fun x => (A.multiplication_smooth x).1
    continuous_inv := continuous_iff_continuousAt.mpr fun x => (A.inversion_smooth x).1 }

theorem emptyBoundary : Contracts.emptyBoundaryType := by
  intro n G t S
  ext x
  simp [boundary, BoundaryData.intrinsicBoundary, BoundaryData.modelFace]

abbrev IsClosedLieSubgroup : Contracts.IsClosedLieSubgroupType := @Bundles.IsClosedLieSubgroup

abbrev LieFiber : Contracts.LieFiberType := @Bundles.LieFiber

abbrev fiberComparison : Contracts.fiberComparisonType := @Bundles.fiberComparison

abbrev leftBracket : Contracts.leftBracketType := @Bundles.leftBracket

abbrev Ad : Contracts.AdType := @Bundles.Ad

end
end JointTopology.Bundles.BLie
