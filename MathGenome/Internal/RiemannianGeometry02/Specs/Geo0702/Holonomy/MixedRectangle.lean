import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Transport

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.MixedRectangle

open Set
open _root_.Geo0702 (PiecewiseSmoothPath)
open _root_.Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.FrobeniusData SmoothManifolds.LeafData
  SmoothManifolds.PathIntegrationData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ExponentialData
  P202.CurveConnectionData
open P202.ExponentialJacobiData (castTangent)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue riemannianGeodesicFamilyValue
  exponentialAtValue)
open Specs.Geo0702.Core.TransportData (transportAtValue)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution IsTangentPath)

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

abbrev UnitTime := Icc (0 : ℝ) 1
def firstTime : UnitTime := ⟨0, by norm_num⟩
def lastTime : UnitTime := ⟨1, by norm_num⟩

/-- The transported initial phase, using the actual path from time zero to t. -/
noncomputable def initialPhase (g : RiemannianMetric S) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (t : UnitTime) : Phase S :=
  ⟨α t, transportAtValue (leviCivitaConnectionValue g) α firstTime t v⟩

/-- The vertical geodesic phase. Completeness permits real vertical times. -/
noncomputable def rectanglePhase (g : RiemannianMetric S) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (z : ℝ × ℝ) : Phase S :=
  (riemannianGeodesicFamilyValue g).curve
    (initialPhase g α v (projIcc 0 1 (by norm_num) z.1)) z.2

/-- Smoothness on a closed piece means local joint smooth extendibility, including
at its endpoints. The extension may depend on the piece at a subdivision node. -/
def SmoothRectanglePiece (Q : ℝ × ℝ → Phase S) (a b : ℝ) : Prop :=
  ∀ z ∈ Icc a b ×ˢ (univ : Set ℝ), ∃ (U : Set (ℝ × ℝ)) (P : ℝ × ℝ → Phase S),
    IsOpen U ∧ z ∈ U ∧
    EqOn P Q (U ∩ (Icc a b ×ˢ (univ : Set ℝ))) ∧
    ∀ w ∈ U, P202.JacobiVariationData.PositionSmoothAt P w

/-- The rectangle formula, its horizontal derivative and its intrinsic endpoint path. -/
def MixedRectangleStatement : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), P202.CompletenessData.LengthMetricComplete g →
    ∀ (E₁ : SmoothSubbundle (tangentBundle S) k) (E₂ : SmoothSubbundle (tangentBundle S) l),
      IsOrthogonalSplitting g E₁ E₂ →
      IsParallelSubbundle (leviCivitaConnectionValue g) E₁ →
      IsParallelSubbundle (leviCivitaConnectionValue g) E₂ →
    ∀ (α : PiecewiseSmoothPath S 0 1), IsTangentPath (tangentDistribution E₁) α →
    ∀ (v : TangentSpace S (α firstTime)), v ∈ E₂.fiber (α firstTime) →
    let C := leviCivitaConnectionValue g
    let F := riemannianGeodesicFamilyValue g
    let Q := rectanglePhase g α v
    let f := IccExtend α.ordered α.toFun
    (∀ (t s : UnitTime),
      ∃ h : (⟨α t, (s : ℝ) • (initialPhase g α v t).2⟩ : Phase S) ∈ exponentialDomain F,
        (Q (t, s)).1 = exponentialAtValue F (α t) ⟨(s : ℝ) • (initialPhase g α v t).2, h⟩) ∧
    (∃ h : (⟨α firstTime, v⟩ : Phase S) ∈ exponentialDomain F,
      (Q (0, 1)).1 = exponentialAtValue F (α firstTime) ⟨v, h⟩) ∧
    ∀ d : Subdivision 0 1,
      (∀ i < d.count, SmoothOnInterval S f (d.point i) (d.point (i + 1))) →
      (∀ i < d.count, ∀ t ∈ Ioo (d.point i) (d.point (i + 1)),
        velocity S f .twoSided t ∈ E₁.fiber (f t)) →
      (∀ i < d.count, SmoothRectanglePiece Q (d.point i) (d.point (i + 1))) ∧
      (∀ i < d.count, ∀ t ∈ Ioo (d.point i) (d.point (i + 1)),
        ∃ (β : PiecewiseSmoothPath S 0 1) (hβ : ∀ s : UnitTime, β s = (Q (t, s)).1)
          (h₀ : f t = β firstTime),
        ∃ J : (s : ℝ) → TangentSpace S (Q (t, s)).1,
          (∀ s : ℝ, HasVelocityWithinAt S (fun r => (Q (r, s)).1) univ t (J s)) ∧
          HasCovariantDerivativeAt C (fun s => (Q (t, s)).1) J 0 0 ∧
          ∀ s : UnitTime,
            J s = castTangent S (hβ s)
              (transportAtValue C β firstTime s (castTangent S h₀ (velocity S f .twoSided t))) ∧
            J s ∈ E₁.fiber (Q (t, s)).1) ∧
      ∃ (γ : PiecewiseSmoothPath S 0 1), (∀ t : UnitTime, γ t = (Q (t, 1)).1) ∧
        IsTangentPath (tangentDistribution E₁) γ ∧
        (∀ (A : Set (SmoothManifolds.ModelData.ModelChart n .euclidean M)),
          IsCountableAdaptedAtlas (tangentDistribution E₁) A →
          letI := leafTopology A k (Q (0, 1)).1
          ∀ T : SmoothManifold k .euclidean (leafSet A k (Q (0, 1)).1),
            HasPlaqueCharts A (Q (0, 1)).1 T →
            ∃! η : PiecewiseSmoothPath T 0 1,
              ∀ t : UnitTime, (η t).val = (Q (t, 1)).1) ∧
        ∃ (A : Set (SmoothManifolds.ModelData.ModelChart n .euclidean M)),
          IsCountableAdaptedAtlas (tangentDistribution E₁) A ∧
          letI := leafTopology A k (Q (0, 1)).1
          ∃ T : SmoothManifold k .euclidean (leafSet A k (Q (0, 1)).1),
            HasPlaqueCharts A (Q (0, 1)).1 T ∧
            ∃! η : PiecewiseSmoothPath T 0 1,
              ∀ t : UnitTime, (η t).val = (Q (t, 1)).1

end Specs.Geo0702.Holonomy.MixedRectangle
