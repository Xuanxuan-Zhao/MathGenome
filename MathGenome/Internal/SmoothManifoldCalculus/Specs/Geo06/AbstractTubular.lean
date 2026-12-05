import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TubularParametrizations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BundleDiscShrinking
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The abstract tubular neighborhood theorem, GEO-06 C06.07. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Specs.Geo06.AbstractTubular

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.ManifoldMapClasses (IsSmoothEmbeddingValue)
open Specs.Geo06.TubularParametrizations
open Set

universe u

/-- The actual normal quotient of the inclusion admits a normalized tubular
parametrization. Any smooth fiber metric gives a smooth positive disc radius
by restricting this parametrization. -/
def abstract_tubularType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} [TopologicalSpace M]
    {s : Set M} (S : SmoothManifold m a s) (A : SmoothManifold n b M),
    intrinsicBoundary S = ∅ → intrinsicBoundary A = ∅ →
    IsSmoothEmbeddingValue S A Subtype.val →
    ∃ N : NormalBundle S A Subtype.val,
      letI := normalTopology N
      ∃ τ : NormalizedTube N,
        ∀ g : SmoothFiberMetric (normalBundle N),
          ∃ (ε : s → ℝ) (σ : NormalizedTube N),
            ScalarSmooth S.smoothStructure.val ε ∧ (∀ p, 0 < ε p) ∧
            σ.tube.source = {z : NormalTotal N | Real.sqrt (g.form z.proj z.snd z.snd) < ε z.proj} ∧
            σ.tube.source ⊆ τ.tube.source ∧ σ.tube.map = τ.tube.map

end Specs.Geo06.AbstractTubular
