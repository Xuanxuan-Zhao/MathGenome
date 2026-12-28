import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrientedEvenStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOrientedOddStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientedEvenStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientedOddStep

namespace JointTopology.OrientedRings

/-- Starting at BSO(1), each odd rank gives the next two presentations. -/
theorem presentation_conditional (evenStep : evenSuccessorType)
    (oddRanks : oddBaseAndStepType) : presentationType := by
  intro K _ hK μ ν m hm
  obtain ⟨base, toOdd⟩ := oddRanks hK μ ν
  induction m with
  | zero => exact (Nat.not_succ_le_zero 0 hm).elim
  | succ n ih =>
    have prev : Odd μ ν n := by
      cases n with
      | zero => exact base
      | succ k => exact (ih (Nat.succ_pos k)).2
    have even : Even μ ν (n + 1) := evenStep hK μ ν n prev
    exact ⟨even, toOdd n even⟩

end JointTopology.OrientedRings

theorem _root_.«JointTopology».«OrientedRings».«presentation» : _root_.«JointTopology».«OrientedRings».«presentationType» :=
  @_root_.«JointTopology».«OrientedRings».«presentation_conditional» (@_root_.«JointTopology».«OrientedRings».«evenSuccessor») (@_root_.«JointTopology».«OrientedRings».«oddBaseAndStep»)
