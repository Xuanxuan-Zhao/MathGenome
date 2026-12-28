import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Partition

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.PartitionData Set
universe u

/-- TOP02-1.1. Smoothness and closed support are tested on the real coordinate
of the interval-valued cutoff. -/
def fixedCutoffType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {L : Type u} [TopologicalSpace L]
    (S : Manifold n a L) (A U : Set L), IsCompact A → IsOpen U → A ⊆ U →
    ∃ η : L → Icc (0 : ℝ) 1,
      ScalarSmooth S.smoothStructure.val (fun x => (η x).val) ∧
      IsCompact (tsupport (fun x => (η x).val)) ∧
      tsupport (fun x => (η x).val) ⊆ U ∧
      ∃ V : Set L, IsOpen V ∧ A ⊆ V ∧ ∀ x ∈ V, (η x).val = 1

end JointTopology.Contracts
