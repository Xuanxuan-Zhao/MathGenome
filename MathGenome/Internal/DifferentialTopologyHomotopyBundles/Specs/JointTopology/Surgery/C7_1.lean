import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAtlasCompatibility

namespace JointTopology.Marking.Contracts
open SmoothManifolds.ModelData SmoothManifolds.AtlasData

/-- TOP02-7.1. Each global coordinate generates its own maximal atlas. -/
def changingMarkingType : Prop :=
  ∃ (c d : ℝ ≃ₜ ModelSpace 1 .euclidean) (A B : Manifold 1 .euclidean ℝ),
    (∀ x, (c x).val 0 = x) ∧ (∀ x, (d x).val 0 = x ^ 3) ∧
    A.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {c.toOpenPartialHomeomorph} ∧
    B.smoothStructure.val = maximalExtension (⊤ : ℕ∞) {d.toOpenPartialHomeomorph} ∧
    A.smoothStructure ≠ B.smoothStructure ∧ ¬ MarkedIsomorphic A B ∧
    UnmarkedDiffeomorphic A B

end JointTopology.Marking.Contracts
