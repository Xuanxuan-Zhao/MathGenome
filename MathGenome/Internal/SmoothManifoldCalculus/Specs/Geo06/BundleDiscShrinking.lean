import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions
import Mathlib.Analysis.Real.Sqrt

/-! The bundle shrinking observation in GEO-06, before C06.07. -/

namespace Specs.Geo06.BundleDiscShrinking

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.PartitionData
open Specs.Geo06.SmoothBundleGluing (SmoothVectorBundleValue)
open Bundle Set

universe u v w

/-- Every open neighborhood of the zero section contains an open disc
neighborhood of positive smooth radius for the specified fiber metric. -/
def exists_smooth_disc_neighborhoodType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundleValue S r ι E} (g : SmoothFiberMetric B)
    (W : Set (TotalSpace (Euclidean r) E)),
    IsOpen W → (∀ p : M, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ W) →
      ∃ ε : M → ℝ, ScalarSmooth S.smoothStructure.val ε ∧ (∀ p, 0 < ε p) ∧
        let D : Set (TotalSpace (Euclidean r) E) :=
          {q | Real.sqrt (g.form q.proj q.snd q.snd) < ε q.proj}
        IsOpen D ∧ (∀ p : M, (⟨p, 0⟩ : TotalSpace (Euclidean r) E) ∈ D) ∧ D ⊆ W

end Specs.Geo06.BundleDiscShrinking
