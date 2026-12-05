import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

/-! The local section and openness assertions of GEO-06 C06.03. -/
namespace Specs.Geo06.SubmersionLocalSections

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open Specs.Geo06.IntrinsicBoundary (intrinsicBoundaryValue)
open Specs.Geo06.ManifoldMapClasses (IsSubmersionValue)

universe u v

/-- The section is smooth on its open domain, and its value at the base
point is the prescribed source point. Its values outside the domain are arbitrary. -/
def local_sectionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    intrinsicBoundaryValue S = ∅ → intrinsicBoundaryValue T = ∅ →
    IsSmoothMap S T f → IsSubmersionValue S.smoothStructure.val T.smoothStructure.val f →
    ∀ p : M, ∃ U : Set N, IsOpen U ∧ f p ∈ U ∧
      ∃ s : N → M, ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val s U ∧
        (∀ y ∈ U, f (s y) = y) ∧ s (f p) = p

/-- Every such submersion is an open map. -/
def isOpenMapType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    intrinsicBoundaryValue S = ∅ → intrinsicBoundaryValue T = ∅ →
    IsSmoothMap S T f → IsSubmersionValue S.smoothStructure.val T.smoothStructure.val f →
    IsOpenMap f

end Specs.Geo06.SubmersionLocalSections
