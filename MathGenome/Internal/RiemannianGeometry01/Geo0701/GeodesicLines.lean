import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.CompleteExponentialData
  P202.KillingHopfData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The position of a phase curve at time (t). -/
def linePosition (q : ℝ → Phase S) (t : ℝ) : M :=
  (q t).1

/-- An entire unit-speed geodesic that minimizes between every pair of times. -/
def IsUnitLine (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (_hC : IsLeviCivita g C) (q : ℝ → Phase S) : Prop :=
  IsGeodesicOn S C Set.univ q ∧
  (∀ t : ℝ, tangentNorm g (linePosition q t) (q t).2 = 1) ∧
  ∀ s t : ℝ, lengthDistance g (linePosition q s) (linePosition q t) = |t - s|

/-- A unit line on which a Riemannian self-isometry acts by a positive translation. -/
def IsPositiveAxis (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (A : M ≃ₜ M) (q : ℝ → Phase S) : Prop :=
  IsRiemannianIsometry g g A ∧
  IsUnitLine g C hC q ∧
  ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ t : ℝ, A (linePosition q t) = linePosition q (t + ℓ)

end Geo0701
