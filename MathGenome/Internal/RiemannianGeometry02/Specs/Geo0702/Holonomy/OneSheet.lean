import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringLifting

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.OneSheet

universe u v

/-- A connected, surjective covering of a simply connected, locally path connected space
is a homeomorphism. Its inverse takes each base point to its prescribed lift. -/
def OneSheetType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (p : E → B), IsCoveringMap p → Function.Surjective p →
      ∃ h : E ≃ₜ B, (∀ e, h e = p e) ∧
        ∀ (b : B) (e : E), p e = b → h.symm b = e

/-- The same conclusion for the surjective open-sheet covering used in P202. -/
def OneSheetOfCovering : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [ConnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (p : E → B), P202Specs.Topology.Covering p →
      ∃ h : E ≃ₜ B, (∀ e, h e = p e) ∧
        ∀ (b : B) (e : E), p e = b → h.symm b = e

end Specs.Geo0702.Holonomy.OneSheet
