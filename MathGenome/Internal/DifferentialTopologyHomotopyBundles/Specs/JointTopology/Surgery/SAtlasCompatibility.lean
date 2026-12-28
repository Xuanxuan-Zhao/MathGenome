import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SMarking

namespace JointTopology.Marking.Contracts
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
universe u

def maximalExtension_eq_iffType : Prop :=
  ∀ {n : ℕ} {a : SmoothManifolds.ModelKind} {X : Type u} [TopologicalSpace X]
    {A B : Set (ModelChart n a X)},
    IsContDiffAtlas (⊤ : ℕ∞) A → IsContDiffAtlas (⊤ : ℕ∞) B →
    (maximalExtension (⊤ : ℕ∞) A = maximalExtension (⊤ : ℕ∞) B ↔
      ∀ c ∈ A, ∀ d ∈ B, ContDiffCompatible (⊤ : ℕ∞) c d)

/-- The smooth structure is the maximal atlas on the fixed space X.
The auxiliary topological chart covers may be chosen independently. -/
def markedIsomorphic_iffType : Prop :=
  ∀ {n : ℕ} {a : SmoothManifolds.ModelKind} {X : Type u} [TopologicalSpace X]
    (A B : Manifold n a X),
    MarkedIsomorphic A B ↔ A.smoothStructure = B.smoothStructure

end JointTopology.Marking.Contracts
