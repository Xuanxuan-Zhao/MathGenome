import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse

set_option autoImplicit false

namespace Specs.Geo0701.RegularExp

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ExponentialJacobiData
open Geo0701Specs.InjectivityRadius

universe u

/-- The open metric ball in the original tangent fiber. -/
def fiberBall {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (p : M)
    (r : ℝ) : Set (TangentSpace S p) :=
  {v | tangentNorm g p v < r}

/-- The exponential is defined, injective, and nonsingular on the open ball. -/
def RegularOnBall {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M) (r : ℝ) : Prop :=
  (∀ v ∈ fiberBall g p r, (⟨p, v⟩ : Phase S) ∈ exponentialDomain F) ∧
  Set.InjOn (fiberExponential F p) (fiberBall g p r) ∧
  ∀ v ∈ fiberBall g p r, Function.Bijective (fiberDifferential S F p v)

def diffeoBallIff : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F → ∀ (p : M) (r : ℝ), 0 < r →
    (DiffeoBallValue g F p r ↔ RegularOnBall g F p r)

def diffeoBallMono : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M) {r R : ℝ},
    0 < r → r ≤ R → DiffeoBallValue g F p R → DiffeoBallValue g F p r

def diffeoBallOfLtInjAt : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M) (r : ℝ),
    0 < r → ENNReal.ofReal r < injAtValue g F p → DiffeoBallValue g F p r

def injAtPos : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F → ∀ p : M, 0 < injAtValue g F p

end Specs.Geo0701.RegularExp
