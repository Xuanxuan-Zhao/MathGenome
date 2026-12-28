import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal

noncomputable section
namespace JointTopology.Bundles.Frames.API

abbrev Std : Expected.StdType := @JointTopology.Bundles.Frames.Std
abbrev GeneralLinear : Expected.GeneralLinearType := @JointTopology.Bundles.Frames.GeneralLinear
abbrev groupTopology : Expected.groupTopologyType := @JointTopology.Bundles.Frames.groupTopology
abbrev pairing : Expected.pairingType := @JointTopology.Bundles.Frames.pairing
abbrev isometryGroup : Expected.isometryGroupType := @JointTopology.Bundles.Frames.isometryGroup
abbrev Frame : Expected.FrameType := @JointTopology.Bundles.Frames.Frame
abbrev orthonormal : Expected.orthonormalType := @JointTopology.Bundles.Frames.orthonormal
abbrev right : Expected.rightType := @JointTopology.Bundles.Frames.right
abbrev Chart : Expected.ChartType := @JointTopology.Bundles.Frames.Chart
abbrev coordinates : Expected.coordinatesType := @JointTopology.Bundles.Frames.coordinates
abbrev frameCoordinates : Expected.frameCoordinatesType := @JointTopology.Bundles.Frames.frameCoordinates
abbrev matrix : Expected.matrixType := @JointTopology.Bundles.Frames.matrix
abbrev chartTopology : Expected.chartTopologyType := @JointTopology.Bundles.Frames.chartTopology
abbrev frameTopology : Expected.frameTopologyType := @JointTopology.Bundles.Frames.frameTopology
abbrev OrthoFrame : Expected.OrthoFrameType := @JointTopology.Bundles.Frames.OrthoFrame
abbrev orthoRight : Expected.orthoRightType := @JointTopology.Bundles.Frames.orthoRight
abbrev Line : Expected.LineType := @JointTopology.Bundles.Frames.Line
abbrev FullFlag : Expected.FullFlagType := @JointTopology.Bundles.Frames.FullFlag
abbrev mapLine : Expected.mapLineType := @JointTopology.Bundles.Frames.mapLine
abbrev mapFlag : Expected.mapFlagType := @JointTopology.Bundles.Frames.mapFlag
abbrev graphChart : Expected.graphChartType := @JointTopology.Bundles.Frames.graphChart
abbrev subspaceTopology : Expected.subspaceTopologyType := @JointTopology.Bundles.Frames.subspaceTopology
abbrev flagTopology : Expected.flagTopologyType := @JointTopology.Bundles.Frames.flagTopology
abbrev Projective : Expected.ProjectiveType := @JointTopology.Bundles.Frames.Projective
abbrev Flag : Expected.FlagType := @JointTopology.Bundles.Frames.Flag
abbrev lineCoordinates : Expected.lineCoordinatesType := @JointTopology.Bundles.Frames.lineCoordinates
abbrev flagCoordinates : Expected.flagCoordinatesType := @JointTopology.Bundles.Frames.flagCoordinates
abbrev projectiveTopology : Expected.projectiveTopologyType := @JointTopology.Bundles.Frames.projectiveTopology
abbrev totalFlagTopology : Expected.totalFlagTopologyType := @JointTopology.Bundles.Frames.totalFlagTopology
abbrev Tautological : Expected.TautologicalType := @JointTopology.Bundles.Frames.Tautological
abbrev tautologicalTopology : Expected.tautologicalTopologyType := @JointTopology.Bundles.Frames.tautologicalTopology
abbrev tautologicalCoordinate : Expected.tautologicalCoordinateType := @JointTopology.Bundles.Frames.tautologicalCoordinate
abbrev normSq : Expected.normSqType := @JointTopology.Bundles.Frames.normSq
abbrev Sphere : Expected.SphereType := @JointTopology.Bundles.Frames.Sphere
abbrev Disk : Expected.DiskType := @JointTopology.Bundles.Frames.Disk
abbrev RankPieces : Expected.RankPiecesType := @JointTopology.Bundles.Frames.RankPieces
abbrev onPieces : Expected.onPiecesType := @JointTopology.Bundles.Frames.onPieces

end JointTopology.Bundles.Frames.API

namespace JointTopology.Bundles.Frames
open Specs.Geo0702.Core.Principal

variable {𝕜 X : Type} [RCLike 𝕜] [TopologicalSpace X] (V : JointTopology.VBundle 𝕜 X)

/-- Specialization to the common universe of the principal bundle interface. -/
def frameAction : RightAction (GeneralLinear 𝕜 V.rank) (Frame V) where
  act := right V
  act_one _ := rfl
  act_mul _ _ _ := rfl

def orthoAction (m : V.Metric) : RightAction (isometryGroup 𝕜 V.rank) (OrthoFrame V m) where
  act := orthoRight V m
  act_one _ := rfl
  act_mul _ _ _ := rfl

end JointTopology.Bundles.Frames
