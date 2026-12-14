import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitTangent

/-! Local topological properties of the unit tangent bundle used in C02.10. -/

set_option autoImplicit false

namespace Geo0701Specs.UnitDirections

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData P202.CutTimeData
open Geo0701Specs.UnitTangent

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

def nonemptyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    0 < n → (g : RiemannianMetric S) → (p : M) → Nonempty (UnitDirection g p)

def compactType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
    letI := unitDirectionTopologyValue g p E
    CompactSpace (UnitDirection g p)

def fiberInclusionContinuousType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
    letI := unitDirectionTopologyValue g p E
    letI := unitTangentTopologyValue g
    Continuous (unitFiberInclusionValue g p)

def projectionContinuousType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S),
    letI := unitTangentTopologyValue g
    Continuous (unitProjectionValue g)

def scalingContinuousType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S),
    letI := unitTangentTopologyValue g
    Continuous (fun tw : ℝ × unitTangentValue g => scaleUnitTangentValue g tw.1 tw.2)

def localSectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (v : UnitDirection g p),
    letI := unitTangentTopologyValue g
    ∃ (U : Set M) (hp : p ∈ U) (s : U → unitTangentValue g),
      IsOpen U ∧ Continuous s ∧ (∀ q : U, unitProjectionValue g (s q) = q.val) ∧
        s ⟨p, hp⟩ = unitFiberInclusionValue g p v

end Geo0701Specs.UnitDirections
