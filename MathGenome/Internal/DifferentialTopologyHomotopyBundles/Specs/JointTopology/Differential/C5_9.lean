import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenEmbed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOpenImmerse

namespace JointTopology.GeneralPosition
open SmoothManifolds ModelData BoundaryInverseData JetAtlas Topology Set Filter
universe u

/-- TOP02-5.9. The embedding is topological with smooth local expressions
of injective derivative. The immersion uses the standard Euclidean atlas. -/
def openStrongBoundsType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    (∃ g : M → Euclidean (2*m), IsEmbedding g ∧
      ∀ x, ∃ (c : Chart S) (F : Euclidean m → Euclidean (2*m)),
        x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
        (∀ᶠ y in 𝓝 x, F (c.val y).val = g y) ∧
        Function.Injective (fderiv ℝ F (c.val x).val)) ∧
    (∃ T : Manifold (2*m-1) .euclidean (Euclidean (2*m-1)),
      euclideanChart _ ∈ T.smoothStructure.val ∧
      ∃ f : M → Euclidean (2*m-1), IsSmoothImmersion S T f)

end JointTopology.GeneralPosition
