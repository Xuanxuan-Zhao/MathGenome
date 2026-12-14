import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MinimizingIndexForm

set_option autoImplicit false

open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.SecondVariationData P202.MinimizingIndexData P202.CurvatureData
  P202.ExponentialData P202.ExponentialJacobiData P202.CompletenessData
  P202.CompleteExponentialData
open P202.CutTimeData (UnitDirection)
open Geo0701Specs.RadialData

namespace Specs.Geo0701.PrecutSegment

universe u

/-- A strictly pre-cut time has a later minimizing time in the actual ray domain. -/
def before_cut_iffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (F : CurveFamily (Phase S))
    (p : M) (v : UnitDirection g p) {t : ℝ}, 0 < t →
    (ENNReal.ofReal t < cutTime g F p v ↔ ∃ s ∈ minimizingTimes g F p v, t < s)

/-- Each nondegenerate subsegment up to a minimizing time is a minimizing affine
segment, with length and endpoint distance equal to its duration. -/
def minimizing_subsegmentType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) {a b s : ℝ},
      s ∈ minimizingTimes g F p v → 0 ≤ a → a < b → b ≤ s →
      Set.Icc a b ⊆ timeDomain F p v ∧
      ∃ γ : PiecewiseC1Curve S a b,
        γ.toFun = (fun r => (F.curve ⟨p, v.val⟩ r).1) ∧
        IsAffineGeodesicSegment C γ a b ∧ IsLengthMinimizing g γ ∧
        length g γ = b - a ∧ lengthDistance g (γ a) (γ b) = b - a

/-- Positive times below cut belong to the actual domain and realize distance. -/
def precut_minimizingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) {t : ℝ},
      0 < t → ENNReal.ofReal t < cutTime g F p v → t ∈ minimizingTimes g F p v

/-- Nonconjugacy and bijectivity hold strictly before cut on the actual
maximal interval, including on incomplete manifolds. -/
def precut_regularType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : UnitDirection g p) {t : ℝ},
      0 < t → ENNReal.ofReal t < cutTime g F p v →
      ∃ ht : t ∈ timeDomain F p v,
        ¬ ConjugateAlong S C R (F.interval ⟨p, v.val⟩) (F.curve ⟨p, v.val⟩)
          ⟨0, (hF ⟨p, v.val⟩).1⟩ ⟨t, ht⟩ ∧
        Function.Bijective (fiberDifferential S F p (t • v.val))

/-- The actual-domain and fixed-center definitions agree if this ray exists at
every positive time. -/
def cutTime_eq_of_positive_domainType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p),
      (∀ t : ℝ, 0 < t → t ∈ timeDomain F p v) →
      cutTime g F p v = P202.CutTimeData.cutTime g F p v

def cutTime_eq_of_completeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p),
      cutTime g F p v = P202.CutTimeData.cutTime g F p v

end Specs.Geo0701.PrecutSegment
