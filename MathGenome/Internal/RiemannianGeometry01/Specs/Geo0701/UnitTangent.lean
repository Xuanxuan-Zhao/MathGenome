import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutPolarDomain

/-! The unit tangent bundle and its cut time in GEO-07-01, C02.10. -/

set_option autoImplicit false
open scoped ENNReal

namespace Geo0701Specs.UnitTangent

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.GeodesicData P202.CutTimeData P202.CutPolarData

universe u

def unitTangentType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Type u

def unitTangentValue : unitTangentType :=
  fun {_} {_} [_] {S} g => {w : Phase S // tangentNorm g w.1 w.2 = 1}

def unitTangentTopologyType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), TopologicalSpace (unitTangentValue g)

noncomputable def unitTangentTopologyValue : unitTangentTopologyType :=
  fun {_} {_} [_] {S} g => TopologicalSpace.induced (Subtype.val : unitTangentValue g → Phase S)
    (phaseTopology S)

def unitDirectionTopologyType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M),
    (TangentSpace S p ≃ₗ[ℝ] Euclidean n) → TopologicalSpace (UnitDirection g p)

def unitDirectionTopologyValue : unitDirectionTopologyType :=
  @directionTopology

def jointCutType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), CurveFamily (Phase S) → unitTangentValue g → ℝ≥0∞

noncomputable def jointCutValue : jointCutType :=
  fun {_} {_} [_] {_} g F w => cutTime g F w.val.1 ⟨w.val.2, w.property⟩

def unitProjectionType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), unitTangentValue g → M

def unitProjectionValue : unitProjectionType :=
  fun {_} {_} [_] {S} _ w => SmoothManifolds.TangentBundleData.projection S w.val

def unitFiberInclusionType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M), UnitDirection g p → unitTangentValue g

def unitFiberInclusionValue : unitFiberInclusionType :=
  fun {_} {_} [_] {_} _ p v => ⟨⟨p, v.val⟩, v.property⟩

def scaleUnitTangentType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S), ℝ → unitTangentValue g → Phase S

def scaleUnitTangentValue : scaleUnitTangentType :=
  fun {_} {_} [_] {_} _ t w => ⟨w.val.1, t • w.val.2⟩

end Geo0701Specs.UnitTangent
