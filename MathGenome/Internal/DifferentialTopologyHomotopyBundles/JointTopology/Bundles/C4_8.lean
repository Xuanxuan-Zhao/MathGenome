import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.C4_8
open Geo0702 Geo0702.CliffordSpec Geo0702.SpinCoverSpec Geo0702.SpinCSpec
open Geo0702.Spin
open private other_sign_class matrixJoint_surjective matrixJoint_kernel from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup

theorem spinDoubleCovers : spinDoubleCoversType := by
  refine ⟨BSpin.spin, SpinCGroup.diagonalPair, SpinCGroup.representativeFormulas,
    SpinCGroup.circleKernel, SpinCGroup.jointKernel, SpinCGroup.productBranches,
    SpinCGroup.smoothJointCover, ?_⟩
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := BSpin.spin.1 n
    obtain ⟨_, _, _, hc⟩ := BSpin.spin.2.2.1 n hn e he
    have sur : Function.Surjective (classOf n) := QuotientGroup.mk_surjective
    exact sur.pathConnectedSpace QuotientGroup.continuous_mk
  · intro d hd
    refine ⟨other_sign_class d hd 1, ?_⟩
    intro h
    exact Circle.neg_ne_self 1 ((SpinCGroup.circleKernel n hn).2.1
      (h.trans (map_one (circle n)).symm))
  · intro e he
    exact ⟨fun x => (SpinCGroup.evenlyCovered hn he x).to_isEvenlyCovered_preimage,
      matrixJoint_surjective hn e, matrixJoint_kernel hn e⟩

end JointTopology.Bundles.C4_8
