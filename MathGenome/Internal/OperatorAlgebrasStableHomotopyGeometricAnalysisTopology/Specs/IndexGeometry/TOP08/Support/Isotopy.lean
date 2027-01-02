import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.AtlasComparison

open JointTopology SmoothManifolds Set

namespace Specs.IndexGeometry.TOP08.Isotopy

/-- Compact-source extension in an arbitrary prescribed interior neighborhood.
The common compact support leaves a whole open neighborhood of the boundary
fixed, so any boundary collar can be shrunk there. Smoothness is joint in
time and space, with ambient extensions in half-charts at the faces. -/
def extension : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (H : unitInterval × M → N),
    CompactSpace M → IsEmbeddingIsotopy S T H →
    ∀ W : Set N, IsOpen W → range H ⊆ W → W ⊆ (boundary T)ᶜ →
    ∃ Φ Ψ : unitInterval × N → N, IsAmbientIsotopy T Φ ∧ IsSmoothPathFamily T T Ψ ∧
      (∀ t, Function.LeftInverse (fun y => Ψ (t,y)) (fun y => Φ (t,y)) ∧
        Function.RightInverse (fun y => Ψ (t,y)) (fun y => Φ (t,y))) ∧
      (∀ t x, Φ (t,H (0,x)) = H (t,x)) ∧
      ∃ K : Set N, IsCompact K ∧ K ⊆ W ∧ ∀ t y, y ∉ K → Φ (t,y) = y

end Specs.IndexGeometry.TOP08.Isotopy
