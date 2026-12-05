import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! The local extension assertion of GEO-06 D04.01. -/

namespace Specs.Geo06.ManifoldLocalExtension

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapData

universe u v

/-- A map from a closed subset into a boundaryless manifold extends to an
open neighborhood if it extends smoothly near each point of the subset. -/
def exists_local_extensionType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {X : Type u} {N : Type v}
    [TopologicalSpace X] [TopologicalSpace N]
    (S : SmoothManifold n a X) (T : SmoothManifold m b N),
    intrinsicBoundary T = ∅ →
    ∀ (A : Set X), IsClosed A → ∀ f : A → N,
    (∀ p : A, ∃ (U : Set X) (hU : IsOpen U), p.val ∈ U ∧
      ∃ g : U → N,
        ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU) T.smoothStructure.val g ∧
        ∀ (q : A) (hq : q.val ∈ U), g ⟨q.val, hq⟩ = f q) →
    ∃ (V : Set X) (hV : IsOpen V) (hAV : A ⊆ V) (G : V → N),
      ManifoldSmooth (openSubsetAtlas S.smoothStructure.val V hV) T.smoothStructure.val G ∧
      ∀ p : A, G ⟨p.val, hAV p.property⟩ = f p

end Specs.Geo06.ManifoldLocalExtension
