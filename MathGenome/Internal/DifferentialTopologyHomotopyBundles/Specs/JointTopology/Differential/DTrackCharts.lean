import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.TrackContracts
open SmoothManifolds SmoothManifolds.ModelData Filter Topology Set
noncomputable section
universe u v

/-- In arbitrary charts the cylinder has a smooth ambient left inverse
(time is retained) and a smooth velocity in the target coordinate frame. -/
def chartsType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (H : unitInterval × M → N), IsClosedManifold S → IsBoundaryless T →
    IsEmbeddingIsotopy S T H →
    let track := fun z : unitInterval × M => (z.1.val, H z)
    IsEmbedding track ∧ IsCompact (range track) ∧
    ∀ z, ∀ c ∈ S.smoothStructure.val, ∀ d ∈ T.smoothStructure.val,
      z.2 ∈ c.source → H z ∈ d.source →
      let src := fun q : unitInterval × M => (q.1.val, (c q.2).val)
      let dst := fun q : unitInterval × M => (q.1.val, (d (H q)).val)
      ∃ (B : ℝ × Euclidean m → Euclidean n)
        (V : ℝ × Euclidean n → Euclidean m) (E : ℝ × Euclidean n → Euclidean n),
        (∀ᶠ p in 𝓝 (src z), ContDiffAt ℝ (⊤ : ℕ∞) B p ∧ V (p.1, B p) = p.2) ∧
        (∀ᶠ p in 𝓝 (dst z), ContDiffAt ℝ (⊤ : ℕ∞) V p ∧ ContDiffAt ℝ (⊤ : ℕ∞) E p) ∧
        ∃ O : Set (ℝ × N), IsOpen O ∧ track z ∈ O ∧ (∀ p ∈ O, p.2 ∈ d.source) ∧
          ∀ q, track q ∈ O → q.2 ∈ c.source ∧ B (src q) = (dst q).2 ∧
            V (dst q) = (src q).2 ∧
            HasDerivWithinAt (fun t : ℝ =>
              (d (H (projIcc 0 1 zero_le_one t, q.2))).val)
              (E (dst q)) (Icc 0 1) q.1.val

end
end JointTopology.TrackContracts
