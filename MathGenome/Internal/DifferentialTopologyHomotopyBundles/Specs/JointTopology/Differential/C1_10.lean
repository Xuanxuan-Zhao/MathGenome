import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTrackCharts
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.Bundle

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  Filter Topology Set
universe u v

/-- Joint smoothness in the induced tangent frames and the velocity equation
in every target chart, using relative derivatives at both ends of the cylinder. -/
def extendVelocityType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (H : unitInterval × M → N), IsClosedManifold S → IsBoundaryless T →
    IsEmbeddingIsotopy S T H → ∀ W : Set N, IsOpen W → range H ⊆ W →
    ∃ (K : FiberCoordinates T) (X : ∀ p : ℝ × N, TangentSpace T p.2),
      (∀ p : ℝ × N, ∀ d, ∀ hd : d ∈ T.smoothStructure.val, p.2 ∈ d.source →
        ∃ E : ℝ × Euclidean n → Euclidean n,
          (∀ᶠ y in 𝓝 (p.1, (d p.2).val), ContDiffAt ℝ (⊤ : ℕ∞) E y) ∧
          ∀ᶠ q : ℝ × N in 𝓝 p, ∀ hq : q.2 ∈ d.source,
            K.equiv d hd q.2 hq (X q) = E (q.1, (d q.2).val)) ∧
      IsCompact (closure {p | X p ≠ 0}) ∧ closure {p | X p ≠ 0} ⊆ Prod.snd ⁻¹' W ∧
      ∀ z, ∀ d, ∀ hd : d ∈ T.smoothStructure.val, ∀ hz : H z ∈ d.source,
        HasDerivWithinAt (fun t : ℝ => (d (H (projIcc 0 1 zero_le_one t, z.2))).val)
          (K.equiv d hd (H z) hz (X (z.1.val, H z))) (Icc 0 1) z.1.val

end JointTopology.Contracts
