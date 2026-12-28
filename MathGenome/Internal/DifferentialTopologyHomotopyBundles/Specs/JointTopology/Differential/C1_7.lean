import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCoordinates

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.TransverseHomotopyData
universe u

def fixedEndpointTransversalityType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s),
    CompactSpace M → IsBoundaryless S → IsBoundaryless T → IsClosed s →
    IsBoundaryless R → IsSmoothEmbedding R T Subtype.val →
    ∀ (f₀ f₁ : M → N) (H : unitInterval × M → N),
    IsSmoothHomotopy S T f₀ f₁ H → IsTransverse S T R f₀ → IsTransverse S T R f₁ →
    ∃ (E : Manifold m .euclidean M) (I : Manifold 1 .halfSpace unitInterval)
      (C : ProductCoordinates 1 .halfSpace m .euclidean .halfSpace)
      (Q : Manifold (1 + m) .halfSpace (unitInterval × M)),
      IsSmooth S E id ∧ IsSmooth E S id ∧
      I.smoothStructure.val = maximalExtension (⊤ : ℕ∞) intervalAtlas ∧
      Q.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C I.smoothStructure.val E.smoothStructure.val) ∧
      ∃ G : unitInterval × M → N, IsSmoothHomotopy S T f₀ f₁ G ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ (t : unitInterval) (x : M),
          (t.val ≤ δ → G (t,x) = f₀ x) ∧ (1 - δ ≤ t.val → G (t,x) = f₁ x)) ∧
        IsSmooth Q T G ∧ IsTransverse Q T R G ∧ IsBoundaryTransverse Q T R G ∧
        (∃ K, IsSmoothHomotopy Q T H G K ∧
          ∀ u x, K (u,0,x) = f₀ x ∧ K (u,1,x) = f₁ x) ∧
        ((G ⁻¹' s).Nonempty → k ≤ n ∧ n - k ≤ 1 + m ∧ IsCompact (G ⁻¹' s) ∧
          ∃ P : Manifold (1 + m - (n - k)) .halfSpace (G ⁻¹' s),
            IsSmoothEmbedding P Q Subtype.val ∧
            boundary P = Subtype.val ⁻¹' (({0} ×ˢ (f₀ ⁻¹' s)) ∪ ({1} ×ˢ (f₁ ⁻¹' s))))

end JointTopology.Differential
