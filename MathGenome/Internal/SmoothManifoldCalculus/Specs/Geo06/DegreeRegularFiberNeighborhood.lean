import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.MapClasses

/-! Regular-fiber neighborhoods used in GEO-06 C06.10. -/

namespace Specs.Geo06.DegreeRegularFiberNeighborhood

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapClassData

universe u v

/-- A proper smooth map of boundaryless manifolds of equal dimension is
evenly covered near each regular value, with one sheet per fiber point.
The diffeomorphisms use the restrictions of the given smooth atlases. -/
def regularFiberNeighborhoodType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N) (f : M → N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    IsSmoothMap S T f → IsProper f →
    ∀ y : N, IsRegularValue S T f y →
    let fiber := f ⁻¹' {y}
    fiber.Finite ∧
      ∃ (V : Set N) (hV : IsOpen V), y ∈ V ∧
        ∃ (U : fiber → Set M) (hU : ∀ x, IsOpen (U x)),
          (∀ x : fiber, x.val ∈ U x) ∧
          Pairwise (fun x x' => Disjoint (U x) (U x')) ∧
          f ⁻¹' V = ⋃ x, U x ∧
          ∀ x : fiber,
            ∃ e : Diffeomorph (openSubsetAtlas S.smoothStructure.val (U x) (hU x))
                (openSubsetAtlas T.smoothStructure.val V hV),
              ∀ p : U x, (e.toEquiv p).val = f p.val

end Specs.Geo06.DegreeRegularFiberNeighborhood
