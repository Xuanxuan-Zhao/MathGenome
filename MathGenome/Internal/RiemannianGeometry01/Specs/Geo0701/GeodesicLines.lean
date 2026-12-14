import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Specs.Geo0701.GeodesicLines

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.CompleteExponentialData
  P202.KillingHopfData

universe u

def linePositionType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → (ℝ → Phase S) → ℝ → M

def linePositionValue : linePositionType.{u} :=
  fun q t => (q t).1

def isUnitLineType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → (g : RiemannianMetric S) →
    (C : Connection (tangentBundle S)) → IsLeviCivita g C → (ℝ → Phase S) → Prop

/-- The line used in D03.11 and D03.13, with its unit-speed parametrization. -/
def isUnitLineValue : isUnitLineType.{u} :=
  fun {_n} {M} [TopologicalSpace M] {S} g C _ q =>
    IsGeodesicOn S C Set.univ q ∧
    (∀ t : ℝ, tangentNorm g (q t).1 (q t).2 = 1) ∧
    (∀ s t : ℝ, lengthDistance g (q s).1 (q t).1 = |t - s|)

def isPositiveAxisType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} → (g : RiemannianMetric S) →
    (C : Connection (tangentBundle S)) → IsLeviCivita g C →
    (M ≃ₜ M) → (ℝ → Phase S) → Prop

/-- An oriented line on which the isometry acts by a positive translation. -/
def isPositiveAxisValue : isPositiveAxisType.{u} :=
  fun g C hC A q =>
    IsRiemannianIsometry g g A ∧
    isUnitLineValue g C hC q ∧
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ t : ℝ, A ((q t).1) = (q (t + ℓ)).1

end Specs.Geo0701.GeodesicLines
