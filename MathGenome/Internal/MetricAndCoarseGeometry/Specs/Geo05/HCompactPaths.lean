import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HStoppedPaths
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Compactness and convergence of based stopped arclength paths. -/

namespace Geo05.CompactPathSpec

open Filter Set StoppedPathSpec TopologicalSpace
open scoped ENNReal Topology

universe u v

def compactSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (o : X), CompactSpace (StoppedPath o)

def metrizableSpace : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X), MetrizableSpace (StoppedPath o)

def tendsto_iff_uniformOn_bounded : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {ι : Type v} {l : Filter ι}
    {p : ι → StoppedPath o} {q : StoppedPath o},
    Tendsto p l (𝓝 q) ↔
      ∀ T : Time, TendstoUniformlyOn (fun i t => curve (p i) t) (fun t => curve q t) l (Iic T)

def subsequence_of_length_tendsto_top : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X}
    (p : ℕ → StoppedPath o), Tendsto (fun n => length (p n)) atTop (𝓝 ⊤) →
    ∃ (r : SegmentSpec.GeodesicRay o) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (p ∘ φ) atTop (𝓝 (ofRay r).val) ∧
      ∀ T : Time, TendstoUniformlyOn (fun n t => curve (p (φ n)) t) r.val atTop (Iic T)

def segments_subsequence_tendsto_ray : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X}
    (x : ℕ → X) (p : ∀ n, SegmentSpec.UnitSegment o (x n)),
    Tendsto (fun n => dist o (x n)) atTop atTop →
    ∃ (r : SegmentSpec.GeodesicRay o) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ T : Time,
        TendstoUniformlyOn (fun n t => curve (ofSegment (p (φ n))).val t) r.val atTop (Iic T)

end Geo05.CompactPathSpec
