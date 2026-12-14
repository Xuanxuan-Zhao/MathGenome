import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GaussWeingarten

set_option autoImplicit false

namespace Geo0701.Specs.C0601

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleMetricData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GaussWeingartenData

universe u

/-- C06.01 on the canonical pullback tangent bundle over the domain of (F).
The inverse of the adapted sum isomorphism gives the tangent and normal
projections. The conclusion includes both projected connection formulas,
the symmetric second fundamental tensor, and its pairing with the shape
operator through the ambient metric. -/
def gaussWeingartenType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (F : M → N) (i : SmoothImmersion S T F),
    IsMetricPreserving g h F i.differential →
    ∀ (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h K →
    let P := P202.PullbackData.bundle (tangentBundle T) S F i.smooth
    letI := P.space.topology
    ∃ (hP : SmoothFiberMetric P.space.bundle)
      (D : Connection P.space.bundle) (W : AdaptedSplitting i P hP),
      (∀ p, hP.form p = h.form (F p)) ∧
      P202.PullbackData.IsPullback (tangentBundle T) K F i.smooth P D ∧
      GaussWeingartenConclusion i P hP g C D W

end Geo0701.Specs.C0601
