import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DPairArcs

namespace JointTopology.ClosedPair
open SmoothManifolds ModelData RegularLevelData PairData DoubleData Filter Topology

def cancelType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M) (T : Ambient m),
    IsClosedManifold S → 3 ≤ m → HasStandardEuclideanChart T →
    ∀ f : M → Euclidean (m+m), IsSmoothImmersion S T f →
    (Bad f).Finite → TripleFree f → (∀ x y, DoublePair f x y → TransverseDouble S T f x y) →
    ∀ p r q z, DoublePair f p r → DoublePair f q z → f p ≠ f q →
    (Odd m ∨ (¬ Nonempty (DetData.SmoothOrientation S)) ∨
      (Even m ∧ ∃ (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T) (s : ℝ),
        HasOrderedSign o t f p r s ∧ HasOrderedSign o t f q z (-s))) →
    ∃ F : M → Euclidean (m+m), IsSmoothImmersion S T F ∧
      (Bad F).Finite ∧ TripleFree F ∧
      (∀ x y, DoublePair F x y ↔ DoublePair f x y ∧ f x ≠ f p ∧ f x ≠ f q) ∧
      ∀ x y, DoublePair F x y →
        F =ᶠ[𝓝 x] f ∧ F =ᶠ[𝓝 y] f ∧ TransverseDouble S T F x y ∧
        ∀ (o : DetData.SmoothOrientation S) (t : DetData.SmoothOrientation T) (s : ℝ), HasOrderedSign o t F x y s ↔ HasOrderedSign o t f x y s

end JointTopology.ClosedPair
