import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientationDoubleCover

/-! The connected-component clauses of C05.02 for the intrinsic orientation cover. -/

set_option autoImplicit false

namespace Specs.Geo06.OrientationCoverComponents

open _root_.SmoothManifolds _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.OrientationCoverData
  _root_.SmoothManifolds.CoveringData Set

universe u

/-- For a connected nonempty base, the canonical cover has exactly two connected
components precisely in the orientable case, and is connected otherwise. -/
def connected_classificationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n a M),
    (Nonempty (ConnectedComponents (Space S) ≃ Bool) ↔ Nonempty (Orientation S)) ∧
      (ConnectedSpace (Space S) ↔ ¬ Nonempty (Orientation S))

/-- An orientation and its deck translate give smooth sections with disjoint
open ranges and a homeomorphism from the two copies of the base. -/
def oriented_decompositionType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.DoubleCover.oriented_decompositionType.{u}

/-- Every component surjects onto the base. In the disconnected case the
projection on each component is an open branch onto the whole base, with
smooth projection and smooth inverse section in the given atlases. -/
def components_over_baseType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n a M) (T : SmoothManifold n a (Space S)),
    IsSmoothCovering T S (projection S) →
      (∀ z : Space S,
        Function.Surjective (fun x : connectedComponent z => projection S x.val)) ∧
      (¬ ConnectedSpace (Space S) → ∀ z : Space S,
        ∃ q : OpenPartialHomeomorph (Space S) M,
          q.source = connectedComponent z ∧ q.target = univ ∧
          EqOn q (projection S) q.source ∧
          ManifoldSmoothOn T.smoothStructure.val S.smoothStructure.val q q.source ∧
          IsSmoothMap S T q.symm ∧ projection S ∘ q.symm = id)

end Specs.Geo06.OrientationCoverComponents
