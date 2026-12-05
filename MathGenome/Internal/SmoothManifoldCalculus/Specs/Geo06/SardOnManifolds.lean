import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldChartNullSets
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

/-! The manifold part of GEO-06 C06.06. -/
namespace Specs.Geo06.SardOnManifolds

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldChartNullSets (IsNullValue IsMixedNullValue)
open Specs.Geo06.ManifoldMapClasses (IsSubmersionAtValue IsRegularValueValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifold ModelTransitionContDiff chartToHalfSpace)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Set

universe u v
set_option linter.checkUnivs false

section Ordinary

variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

/-- Critical values are images of points where the full tangent differential
(including the normal direction at a boundary point) fails to be surjective. -/
def criticalValuesValue (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (f : M → N) : Set N :=
  f '' {p | ¬ IsSubmersionAtValue S.smoothStructure.val T.smoothStructure.val f p}

def criticalValuesType := type_of% @criticalValuesValue

end Ordinary

def sardType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    IsSmoothMap S T f → IsNullValue T (criticalValuesValue S T f)

def image_null_of_dimension_ltType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    IsSmoothMap S T f → m < n → IsNullValue T (range f)

def regularValues_denseType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    IsSmoothMap S T f → 0 < n →
      Dense {y | IsRegularValueValue S.smoothStructure.val T.smoothStructure.val f y}

def criticalValues_target_zeroType : Prop :=
  ∀ {m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold 0 b N) (f : M → N),
    IsSmoothMap S T f → criticalValuesValue S T f = ∅

/-- The uniform half-space structure is the maximal extension of the
transported original atlas. The transport preserves the underlying points. -/
def IsHalfSpacePresentation {n : ℕ} {X : Type u} [TopologicalSpace X]
    (S : MixedSmoothManifold n X) (S' : SmoothManifold n .halfSpace X) : Prop :=
  ∃ e : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace),
    e.source = univ ∧ ModelTransitionContDiff (⊤ : ℕ∞) e ∧
    S'.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (chartToHalfSpace e '' S.smoothStructure.val)

/-- The same conclusions in the original charts of manifolds whose chart
models can vary within each atlas. The full tangent is computed in the
corresponding half-space presentation. -/
def mixed_sardType : Prop :=
  ∀ {m n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (S : MixedSmoothManifold m M) (T : MixedSmoothManifold n N) (f : M → N),
    (∀ p, mixedManifoldContDiffAtValue (⊤ : ℕ∞) S.smoothStructure.val T.smoothStructure.val f p) →
    ∃ (S' : SmoothManifold m .halfSpace M) (T' : SmoothManifold n .halfSpace N),
      IsHalfSpacePresentation S S' ∧ IsHalfSpacePresentation T T' ∧ IsSmoothMap S' T' f ∧
      IsMixedNullValue T (criticalValuesValue S' T' f) ∧
      (m < n → IsMixedNullValue T (range f)) ∧
      (0 < n → Dense {y | IsRegularValueValue S'.smoothStructure.val T'.smoothStructure.val f y}) ∧
      (n = 0 → criticalValuesValue S' T' f = ∅)

end Specs.Geo06.SardOnManifolds
