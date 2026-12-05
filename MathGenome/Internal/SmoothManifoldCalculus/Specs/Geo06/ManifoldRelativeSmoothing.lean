import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMaps
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

/-! GEO-06 D04.01, relative smoothing with control of the homotopy graphs. -/

set_option autoImplicit false

namespace Specs.Geo06.ManifoldRelativeSmoothing

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapData Set

universe u v

/-- A continuous extension of locally smoothly extendible data on a closed set
can be smoothed relative to that set, inside any open neighborhood of its graph. -/
def relative_manifold_smoothingType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {X : Type u} {N : Type v}
    [TopologicalSpace X] [TopologicalSpace N]
    (S : SmoothManifold n a X) (T : SmoothManifold m b N),
    intrinsicBoundary T = ∅ →
    ∀ (A : Set X) (f : A → N), IsClosed A →
    (∀ p : A, ∃ (U : Set X) (hU : IsOpen U), p.val ∈ U ∧
      ∃ g : U → N,
        ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU) T.smoothStructure.val g ∧
        ∀ (x : A) (hx : x.val ∈ U), g ⟨x.val, hx⟩ = f x) →
    ∀ (F : X → N), Continuous F → (∀ x : A, F x.val = f x) →
    ∀ (W : Set (X × N)), IsOpen W → (∀ x : X, (x, F x) ∈ W) →
    ∃ G : X → N, IsSmoothMap S T G ∧
      ∃ H : Icc (0 : ℝ) 1 × X → N, Continuous H ∧
        (∀ x : X, H (⟨0, by simp⟩, x) = F x) ∧
        (∀ x : X, H (⟨1, by simp⟩, x) = G x) ∧
        (∀ (t : Icc (0 : ℝ) 1) (x : A), H (t, x.val) = f x) ∧
        ∀ (t : Icc (0 : ℝ) 1) (x : X), (x, H (t, x)) ∈ W

end Specs.Geo06.ManifoldRelativeSmoothing
