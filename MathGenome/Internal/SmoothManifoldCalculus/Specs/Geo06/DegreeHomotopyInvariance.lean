import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProperMapDegree
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InteriorHomotopyEquivalence

/-! Proper smooth homotopy invariance and the compact-source continuous
homotopy invariance of the integer degree in GEO-06 C06.10. -/

set_option autoImplicit false

namespace Specs.Geo06.DegreeHomotopyInvariance

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.InteriorHomotopyData _root_.SmoothManifolds.MapClassData
open Specs.Geo06.ProperMapDegree (degreeValue)

universe u

/-- The homotopy is smooth on the closed cylinder and has compact preimages
of compact sets. The target is nonempty and connected. -/
def proper_smooth_homotopyType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f₀ f₁ : M → N)
    (hf₀ : IsSmoothMap S T f₀) (hf₁ : IsSmoothMap S T f₁)
    (hp₀ : IsProper f₀) (hp₁ : IsProper f₁)
    (H : HomotopyTime × M → N),
    SmoothHomotopy S.smoothStructure.val T.smoothStructure.val H → IsProper H →
    (∀ p, H (timeZero, p) = f₀ p) → (∀ p, H (timeOne, p) = f₁ p) →
    degreeValue hS hT o q f₀ hf₀ hp₀ = degreeValue hS hT o q f₁ hf₁ hp₁

/-- Compactness of the source makes both smooth endpoint maps proper. The
interpolating homotopy is only required to be continuous. -/
def compact_continuous_homotopyType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f₀ f₁ : M → N)
    (hf₀ : IsSmoothMap S T f₀) (hf₁ : IsSmoothMap S T f₁),
    (∃ H : HomotopyTime × M → N, Continuous H ∧
      (∀ p, H (timeZero, p) = f₀ p) ∧ (∀ p, H (timeOne, p) = f₁ p)) →
    ∃ (hp₀ : IsProper f₀) (hp₁ : IsProper f₁),
      degreeValue hS hT o q f₀ hf₀ hp₀ = degreeValue hS hT o q f₁ hf₁ hp₁

end Specs.Geo06.DegreeHomotopyInvariance
