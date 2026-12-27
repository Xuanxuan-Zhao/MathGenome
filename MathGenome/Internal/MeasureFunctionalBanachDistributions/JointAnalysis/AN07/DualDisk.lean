import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualDisk

namespace JointAnalysis.AN07.DualDisk

/-- The disk of a continuous seminorm on a Hausdorff locally convex space. -/
abbrev disk : DualDiskSpec.diskType :=
  fun {_ _} _ _ _ _ _ _ _ _ p _ => dualDisk p

theorem mem_dualDisk_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : Seminorm 𝕜 E} {f : E →L[𝕜] 𝕜} :
    f ∈ dualDisk p ↔ ∀ x : E, ‖f x‖ ≤ p x :=
  Iff.rfl

end JointAnalysis.AN07.DualDisk
