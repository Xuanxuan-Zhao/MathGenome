import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothQuotientDescent

/-! GEO-06 D04.02, Euclidean retraction and a smoothness test. -/

namespace Specs.Geo06.EuclideanRetraction

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.EmbeddedData
open Specs.Geo06.ManifoldMapClasses (IsProperValue IsSmoothEmbeddingValue)
open Specs.Geo06.SmoothQuotientDescent (HasSmoothLocalSectionsValue)
open Set

universe u v w

/-- The same proper embedding gives the retraction and both tests for maps
of ordinary smooth manifolds, allowing boundary in the source of a test. -/
def exists_euclidean_retractionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {N : Type u} [TopologicalSpace N]
    (S : SmoothManifold n a N), intrinsicBoundary S = ∅ →
    ∃ (A : SmoothManifold (2 * n + 1) .euclidean (Euclidean (2 * n + 1)))
      (e : N → Euclidean (2 * n + 1)),
      A.smoothStructure.val = maximalExtension ⊤ {euclideanChart (2 * n + 1)} ∧
      IsSmoothEmbeddingValue S A e ∧ IsProperValue e ∧ IsClosed (range e) ∧
      ∃ (Q : SmoothManifold n a (range e)) (eQ : N ≃ₜ range e),
        (∀ x, (eQ x).val = e x) ∧
        Q.smoothStructure.val = transportAtlas eQ S.smoothStructure.val ∧
        IsSmoothMap S Q eQ ∧ IsSmoothMap Q S eQ.symm ∧
        IsSmoothEmbeddingValue Q A Subtype.val ∧
        ∃ (U : Set (Euclidean (2 * n + 1))) (hU : IsOpen U) (hQU : range e ⊆ U)
          (R : U → range e),
          ManifoldSmooth (openSubsetAtlas A.smoothStructure.val U hU) Q.smoothStructure.val R ∧
          (∀ p : range e, R ⟨p.val, hQU p.property⟩ = p) ∧
          ∀ {m : ℕ} {b : ModelKind} {X : Type v} [TopologicalSpace X]
            (T : SmoothManifold m b X) (f : X → N),
            (IsSmoothMap T S f ↔ IsSmoothMap T A (e ∘ f)) ∧
            ∀ {k : ℕ} {c : ModelKind} {Y : Type w} [TopologicalSpace Y]
              (P : SmoothManifold k c Y) (q : Y → X),
              Function.Surjective q → IsSmoothMap P T q →
              HasSmoothLocalSectionsValue P T q →
              IsSmoothMap P A (e ∘ f ∘ q) → IsSmoothMap T S f

end Specs.Geo06.EuclideanRetraction
