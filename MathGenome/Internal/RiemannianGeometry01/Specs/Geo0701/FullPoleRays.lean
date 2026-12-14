import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed

set_option autoImplicit false

namespace Specs.Geo0701.FullPoleRays

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.ExponentialData P202.CompletenessData
  P202.CompleteExponentialData P202.CutTimeData P202.CutPolarData
  SmoothManifolds.PartitionData

universe u

/-- The radial and regular distance domains at one of the two poles. -/
def PoleRays {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p q : M) (b : ℝ) : Prop :=
  (∀ v : UnitDirection g p,
    fiberExponential F p (b • v.val) = q ∧
    minimizingTimes g F p v = Icc 0 b ∧ cutTime g F p v = ENNReal.ofReal b) ∧
  {x | lengthDistance g p x < b} = ({q} : Set M)ᶜ ∧
  cutLocus g F p = {q} ∧
  polarDomain g F p = Ioo 0 b ×ˢ (univ : Set (UnitDirection g p)) ∧
  regularDomain g F p = (({p} : Set M) ∪ {q})ᶜ ∧
  BijOn (polarMap g F p) (Ioo 0 b ×ˢ (univ : Set (UnitDirection g p))) (({p} : Set M) ∪ {q})ᶜ ∧
  ∀ x ∈ (({p} : Set M) ∪ {q})ᶜ,
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val (lengthDistance g p) x

/-- The distance-sum equality forces every radial geodesic from each pole
to minimize to the opposite pole at the common cut time. -/
def full_pole_raysType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F →
    ∀ (p q : M) (b : ℝ), 0 < b → lengthDistance g p q = b →
    (∀ x : M, lengthDistance g p x + lengthDistance g q x = b) →
    PoleRays g F p q b ∧ PoleRays g F q p b

end Specs.Geo0701.FullPoleRays
