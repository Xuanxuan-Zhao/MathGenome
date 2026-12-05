import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalSmoothFlow
import Mathlib.Topology.Compactness.Compact

/-! The escape and completeness conclusions of GEO-06 C03.03. -/
namespace Specs.Geo06.CompactSupportCompleteness

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData Set
open Specs.Geo06.MaximalIntegralCurves (IsMaximalThroughValue)

universe u

/-- At a finite upper endpoint, the trajectory eventually lies outside every compact set. -/
def escape_rightType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (p : M) (I : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      IsMaximalThroughValue X p I γ → ∀ b : ℝ, IsLUB I.carrier b →
      ∀ K : Set M, IsCompact K → ∃ ε : ℝ, 0 < ε ∧
        ∀ t ∈ I.carrier, b - ε < t → γ t ∉ K

/-- At a finite lower endpoint, the trajectory eventually lies outside every compact set. -/
def escape_leftType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (p : M) (I : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      IsMaximalThroughValue X p I γ → ∀ b : ℝ, IsGLB I.carrier b →
      ∀ K : Set M, IsCompact K → ∃ ε : ℝ, 0 < ε ∧
        ∀ t ∈ I.carrier, t < b + ε → γ t ∉ K

/-- Compactness of the closure of the nonzero locus implies global existence. -/
def compact_support_completeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B), IsCompact (sectionSupport X.val) →
    ∀ (p : M) (I : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      IsMaximalThroughValue X p I γ → I.carrier = univ

/-- Every smooth field on a compact boundaryless manifold is complete. -/
def compact_manifold_completeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (X : SmoothField B) (p : M) (I : D13Unified.OpenTimeInterval) (γ : ℝ → M),
      IsMaximalThroughValue X p I γ → I.carrier = univ

end Specs.Geo06.CompactSupportCompleteness
