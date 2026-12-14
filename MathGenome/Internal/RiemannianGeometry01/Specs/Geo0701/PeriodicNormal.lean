import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedGeodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ParallelLoopSign
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicCriticalityCorners

set_option autoImplicit false

namespace Geo0701.PeriodicNormal.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ParallelData
open P202.CriticalityData P202.CurveConnectionData
open Set

universe u

/-- The position loop traversed during the specified period, with affine parameter
on the unit interval. -/
noncomputable def phaseLoop {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)}
    {L : ℝ} {q : ℝ → Phase S}
    (hq : Geo0701.Specs.ClosedGeodesics.isClosedGeodesic C L q) :
    Geo0701.FreeLoops.Specs.Loop M :=
  Geo0701.FreeLoops.Specs.normalize hq.1
    ⟨fun t => (q t).1, by
      change Continuous (Set.domRestrict (Icc 0 L) (fun t : ℝ => (q t).1))
      apply continuousOn_iff_continuous_domRestrict.mp
      intro t ht
      exact ((continuousWithinAt_univ _ _).1 (hq.2.1 t (mem_univ t)).1.1).continuousWithinAt⟩
    (congrArg (fun z : Phase S => z.1) (by simpa only [zero_add] using (hq.2.2.1 0).symm))

/-- Synge's parity and orientation conditions give a globally smooth periodic
parallel unit field perpendicular to the actual geodesic velocity. -/
def existsPeriodicNormalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsMetricConnection C g →
    ∀ (L : ℝ) (q : ℝ → Phase S)
      (hq : Geo0701.Specs.ClosedGeodesics.isUnitClosedGeodesic g C L q),
      (Even n ∧ ¬ Geo0701.LoopOrientation.Specs.Reversing S (phaseLoop hq.1) ∨
        Odd n ∧ Geo0701.LoopOrientation.Specs.Reversing S (phaseLoop hq.1)) →
      ∃ V : (t : ℝ) → TangentSpace S (q t).1,
        SmoothFieldAlongOn S (fun t => (q t).1) V univ ∧
        Function.Periodic (fun t => (⟨(q t).1, V t⟩ : Phase S)) L ∧
        ∀ t : ℝ, HasCovariantDerivativeAt C (fun t => (q t).1) V t 0 ∧
          tangentNorm g (q t).1 (V t) = 1 ∧ pairing g (q t).1 (V t) (q t).2 = 0

end Geo0701.PeriodicNormal.Specs
