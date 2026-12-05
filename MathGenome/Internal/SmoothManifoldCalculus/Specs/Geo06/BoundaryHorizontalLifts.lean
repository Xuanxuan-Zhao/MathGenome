import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundarySubmersionFibers
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.SectionExtension

/-! The boundary-tangent splitting used in GEO-06 D02.06. -/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Specs.Geo06.BoundaryHorizontalLifts

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.BoundaryRegularLevelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.SectionExtensionData
open Specs.Geo06.VerticalBundle (VerticalTangentBundle)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

section

variable {m n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold m a M} {T : SmoothManifold n b N} {p : M → N}
  {hp : IsSmoothMap S T p}

/-- The reverse arrow of the given vertical exact sequence. -/
abbrev HorizontalMorphism (V : VerticalTangentBundle S T p hp) :=
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := V.source.realization.space.topology
  SmoothBundleMorphism V.pullback.space.bundle V.source.realization.space.bundle

/-- The right-inverse identity and tangency to the actual induced boundary. -/
def IsBoundaryHorizontal (V : VerticalTangentBundle S T p hp)
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
    (hD : IsNaturalBoundaryStructure S D) (H : HorizontalMorphism V) : Prop :=
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := V.source.realization.space.topology
  (∀ x v, V.differential.linearMap x (H.linearMap x v) = v) ∧
    ∀ x : intrinsicBoundary S, ∀ v,
      H.linearMap x.val v ∈ LinearMap.range (differentialValue D S Subtype.val hD.1 x)

end

/-- Properness and surjectivity of the underlying map are used later in the
flow argument. The splitting itself only needs the two submersion conditions. -/
def exists_boundary_horizontalType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N),
    intrinsicBoundary T = ∅ → ∀ hp : IsSmoothMap S T p, IsSubmersion S T p →
    ∀ (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
      (hD : IsNaturalBoundaryStructure S D),
      IsSubmersion D T (fun q => p q.val) →
    ∀ V : VerticalTangentBundle S T p hp,
      ∃ H : HorizontalMorphism V, IsBoundaryHorizontal V hD H

/-- Applying the splitting to the pulled-back base field gives a smooth field,
with the prescribed projection and image along the boundary. -/
def lift_smooth_fieldType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N)
    (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp)
    (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
    (hD : IsNaturalBoundaryStructure S D) (H : HorizontalMorphism V),
    IsBoundaryHorizontal V hD H →
    letI := V.target.realization.space.topology
    letI := V.pullback.space.topology
    letI := V.source.realization.space.topology
    ∀ X : (y : N) → TangentSpace T y,
      SmoothSection V.target.realization.space.bundle X →
      let Y := fun x => H.linearMap x (X (p x))
      SmoothSection V.source.realization.space.bundle Y ∧
        (∀ x, differentialValue S T p hp x (Y x) = X (p x)) ∧
        (∀ x : intrinsicBoundary S,
          Y x.val ∈ LinearMap.range (differentialValue D S Subtype.val hD.1 x)) ∧
        closure {x | Y x ≠ 0} ⊆ p ⁻¹' closure {y | X y ≠ 0}

end Specs.Geo06.BoundaryHorizontalLifts
