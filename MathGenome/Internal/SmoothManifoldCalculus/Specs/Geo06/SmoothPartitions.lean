import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The partition and local bump assertions of GEO-06 C01.06. -/
namespace Specs.Geo06.SmoothPartitions

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.PartitionData Set
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue SmoothManifoldValue)
open scoped Topology ENNReal

universe u v w

/-- The ordinary Euclidean closed ball in the existing coordinate representation. -/
abbrev coordinateClosedBall {n : ℕ} (x : Euclidean n) (r : ℝ) : Set (Euclidean n) :=
  WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) r

/-- Scalar smoothness in the original charts, whose kinds may vary. -/
def MixedScalarSmoothType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
    Set (MixedModelChartValue n M) → (M → ℝ) → Prop

def MixedScalarSmoothValue : MixedScalarSmoothType.{u} :=
  fun A f => ∀ x, ContinuousAt f x ∧ ∀ e ∈ A, x ∈ e.2.source →
    LocalCoordinateExtension (⊤ : ℕ∞) (fun y => (e.2 y).val) (fun y (_ : Fin 1) => f y) x

/-- One ambient smooth function gives both the Euclidean and relative bumps
with the prescribed radii. -/
def exists_model_ball_bumpType : Prop :=
  ∀ (n : ℕ) (a : ModelKind) (x : ModelSpace n a) (r R : ℝ), 0 < r → r < R →
    ∃ b : Euclidean n → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧
      (∀ y, b y ∈ Icc (0 : ℝ) 1) ∧
      EqOn b (fun _ => 1) (coordinateClosedBall x.val r) ∧
      sectionSupport b ⊆ coordinateClosedBall x.val R ∧
      sectionSupport (fun y : ModelSpace n a => b y.val) ⊆
        Subtype.val ⁻¹' coordinateClosedBall x.val R ∧
      IsCompact (sectionSupport (fun y : ModelSpace n a => b y.val))

/-- Transport the ambient bump through the given chart and extend it by zero. -/
def exists_chart_ball_bumpType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) (e : MixedModelChartValue n M),
    e ∈ S.smoothStructure.val → ∀ x : M, x ∈ e.2.source →
    ∀ r R : ℝ, 0 < r → r < R →
    Subtype.val ⁻¹' coordinateClosedBall (e.2 x).val R ⊆ e.2.target →
    ∃ b : Euclidean n → ℝ, ∃ f : M → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) b ∧
      f = e.2.source.indicator (fun y => b (e.2 y).val) ∧
      MixedScalarSmoothValue S.smoothStructure.val f ∧
      (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      EqOn f (fun _ => 1) (e.2.symm '' (Subtype.val ⁻¹' coordinateClosedBall (e.2 x).val r)) ∧
      sectionSupport f ⊆ e.2.symm '' (Subtype.val ⁻¹' coordinateClosedBall (e.2 x).val R) ∧
      IsCompact (sectionSupport f)

/-- Local compactly supported bumps for the uniform model presentation. -/
abbrev exists_local_bumpType :=
  _root_.Specs.SmoothManifolds.Localization.Partitions.exists_local_bumpType.{u}

/-- The partition of unity indexed by an arbitrary open cover. -/
abbrev exists_smooth_partitionType :=
  _root_.Specs.SmoothManifolds.Localization.Partitions.exists_smooth_partitionType.{u,v}

/-- Refinement weights may be grouped by their assigned cover indices. -/
abbrev group_smooth_partitionType :=
  _root_.Specs.SmoothManifolds.Localization.Partitions.group_smooth_partitionType.{u,v,w}

/-- The same partition assertion in the given mixed atlas. -/
def exists_mixed_smooth_partitionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : MixedSmoothManifoldValue n M) {ι : Type v} (U : ι → Set M),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ ρ : ι → M → ℝ,
      (∀ i, MixedScalarSmoothValue S.smoothStructure.val (ρ i)) ∧
      (∀ i x, 0 ≤ ρ i x) ∧ LocallyFinite (fun i => sectionSupport (ρ i)) ∧
      (∀ x, ∑ᶠ i, ρ i x = 1) ∧ IsSubordinate U ρ

end Specs.Geo06.SmoothPartitions
