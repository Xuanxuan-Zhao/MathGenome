import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics

set_option autoImplicit false

namespace Geo0701.ClosedGeodesics

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.GeodesicData P202.MetricData

universe u

/-- An all-time phase geodesic with a specified positive period and nonconstant position. -/
def isClosedGeodesic : Specs.ClosedGeodesics.IsClosedGeodesicType.{u} :=
  @Specs.ClosedGeodesics.isClosedGeodesic

/-- The integral of the metric speed over the specified period. -/
noncomputable def closedGeodesicLength : Specs.ClosedGeodesics.ClosedGeodesicLengthType.{u} :=
  @Specs.ClosedGeodesics.closedGeodesicLength

/-- A closed geodesic whose metric speed is one at every time. -/
def isUnitClosedGeodesic : Specs.ClosedGeodesics.IsUnitClosedGeodesicType.{u} :=
  @Specs.ClosedGeodesics.isUnitClosedGeodesic

/-- The lengths obtained from all nonconstant closed geodesics and all their positive periods. -/
def closedGeodesicLengths : Specs.ClosedGeodesics.ClosedGeodesicLengthsType.{u} :=
  @Specs.ClosedGeodesics.closedGeodesicLengths

/-- The extended nonnegative infimum of the closed-geodesic lengths. -/
noncomputable def ell : Specs.ClosedGeodesics.EllType.{u} :=
  @Specs.ClosedGeodesics.ell

theorem ell_eq_top_of_no_closed_geodesic
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (h : ¬ ∃ (P : ℝ) (q : ℝ → Phase S), isClosedGeodesic C P q) :
    ell g C = ⊤ := by
  have hempty : closedGeodesicLengths g C = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro L hL
    obtain ⟨P, q, hq, _⟩ := hL
    exact h ⟨P, q, hq⟩
  change sInf (closedGeodesicLengths g C) = ⊤
  rw [hempty, sInf_empty]

end Geo0701.ClosedGeodesics
