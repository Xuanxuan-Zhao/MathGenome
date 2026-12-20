import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Surface.C0516
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PlanarRegionEuler

open Set Topology

namespace Geo0702.Surface.C0516

open P202Specs.EulerPoincare (HomologyFiniteType)
open Geo0702.Surface.PlaneRegions.Spec (planarRegionValue topologicalEulerValue)

theorem planarRegionEuler_conditional : Spec.planarRegionEuler :=
  P202.PlanarRegionEuler.planarRegionEuler

theorem planarClosureEuler_conditional : Spec.planarClosureEuler := by
  intro U hOpen hConn hCompact b hb c hDisjoint hBoundary hOneSided
  have hClosure : closure (interior (closure U)) = closure U := by
    exact isClosed_closure.closure_interior_subset.antisymm
      (closure_mono hOpen.subset_interior_closure)
  let R : planarRegionValue :=
    { domain := interior (closure U)
      open_domain := isOpen_interior
      connected_domain :=
        hConn.subset_closure hOpen.subset_interior_closure interior_subset
      compact_closure := hClosure.symm ▸ hCompact
      boundaryCount := b
      boundaryCount_pos := hb
      curve := c
      disjoint_curves := hDisjoint
      boundary_eq := by
        rw [frontier, hClosure, interior_interior, ← isClosed_closure.frontier_eq]
        exact hBoundary
      one_sided := hOneSided }
  obtain ⟨h, hEuler, hOrientation⟩ := planarRegionEuler_conditional R
  refine ⟨?_, R, rfl, rfl, fun _ => rfl, hOrientation⟩
  have hResult :
      ∃ h : HomologyFiniteType ℚ (closure (interior (closure U))),
        topologicalEulerValue
          (closure (interior (closure U))) h = 2 - (b : ℤ) := ⟨h, hEuler⟩
  rwa [hClosure] at hResult

end Geo0702.Surface.C0516

theorem _root_.«Geo0702».«Surface».«C0516».«planarClosureEuler» : _root_.«Geo0702».«Surface».«C0516».«Spec».«planarClosureEuler» :=
  @_root_.«Geo0702».«Surface».«C0516».«planarClosureEuler_conditional»
theorem _root_.«Geo0702».«Surface».«C0516».«planarRegionEuler» : _root_.«Geo0702».«Surface».«C0516».«Spec».«planarRegionEuler» :=
  @_root_.«Geo0702».«Surface».«C0516».«planarRegionEuler_conditional»
