import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_8

namespace JointTopology.GeneralPosition
open SmoothManifolds ModelData JetAtlas Topology Set Filter
universe u

/-- Embedding half of TOP02-5.9, in the same split Euclidean coordinates as
TOP02-4.3. The immersion condition uses smooth local representatives. -/
def openEmbeddingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsBoundaryless S → 2 ≤ m → ¬ IsCompact (univ : Set M) →
    ∃ g : M → ℝ × Euclidean (2*m-1), IsEmbedding g ∧
      ∀ x, ∃ (c : Chart S) (F : Euclidean m → ℝ × Euclidean (2*m-1)),
        x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
        (∀ᶠ y in 𝓝 x, F (c.val y).val = g y) ∧
        Function.Injective (fderiv ℝ F (c.val x).val)

end JointTopology.GeneralPosition
