import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.RayRigidity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TimelikeMaximum

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set

universe u

/-- The timelike radial segment bounds the length of a locally Lipschitz future
causal competitor in the normal neighborhood. Equality characterizes
nondecreasing absolutely continuous reparametrizations, allowing pauses. -/
def TimelikeMaximumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C →
    ∀ h : RiemannianMetric S, IsInTimeChart o h U →
    ∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
    N.log (c a) (c b) ∈ o.future (c a) →
    let v := N.log (c a) (c b)
    let D := Real.sqrt (-N.logEnergy g.toPseudoMetric (c a) (c b))
    let L := lorentzianLength g.toPseudoMetric c a b
    L ≤ D ∧ (L = D ↔
      ∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ a b ∧
        MonotoneOn ρ (Icc a b) ∧ MapsTo ρ (Icc a b) (Icc 0 1) ∧
        SurjOn ρ (Icc a b) (Icc 0 1) ∧
        ∀ t ∈ Icc a b, c t = (F.curve ⟨c a, v⟩ (ρ t)).1)

end Specs.Geo0702.Causal.TimelikeMaximum
