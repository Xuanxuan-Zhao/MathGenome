import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GaussLemma

/-! C01.06, the time-one exponential and normal coordinates. The imported
propositions refer to the canonical time-one slice of the maximal geodesic
flow, its position there, and actual smooth atlas charts. -/

set_option autoImplicit false

namespace Specs.Geo0701.C0106

open P202Specs.Geometry
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData P202.MetricData

universe u

def familyExists : Prop := ExponentialNormalCoordinates.family_existsType.{u}
def domainOpen : Prop := ExponentialNormalCoordinates.domain_openType.{u}
def zeroSection : Prop := ExponentialNormalCoordinates.zero_sectionType.{u}
def fiberStarShaped : Prop := ExponentialNormalCoordinates.fiber_star_shapedType.{u}
def smooth : Prop := ExponentialNormalCoordinates.smoothType.{u}
def derivativeZero : Prop := ExponentialNormalCoordinates.derivative_zeroType.{u}
def orthonormalExists : Prop := ExponentialNormalCoordinates.orthonormal_existsType.{u}
def normalChartExists : Prop := ExponentialNormalCoordinates.normal_chart_existsType.{u}
def normalChartIdentities : Prop := ExponentialNormalCoordinates.normal_chart_identitiesType.{u}
def differentialCoordinates : Prop := ExponentialJacobi.differential_coordinatesType.{u}

/-- The time set for a radial line in the exponential domain is exactly the
maximal interval of the geodesic with that initial velocity. -/
def radialIdentity : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p) (t : ℝ),
      (t ∈ (F.interval ⟨p, v⟩).carrier ↔
        (⟨p, t • v⟩ : Phase S) ∈ exponentialDomain F) ∧
      (t ∈ (F.interval ⟨p, v⟩).carrier →
        fiberExponential F p (t • v) = (F.curve ⟨p, v⟩ t).1)

/-- The entry in row i and column j of the fiber differential is the i-th
component of the chart derivative applied to the j-th coordinate vector. -/
def differentialMatrix : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p), (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hd : d ∈ S.smoothStructure.val) (hp : p ∈ e.source)
      (hq : fiberExponential F p v ∈ d.source),
      let E := (tangentStructure S).fiberCoordinates.equiv e he p hp
      let D := (tangentStructure S).fiberCoordinates.equiv d hd (fiberExponential F p v) hq
      ∀ i j : Fin n,
        D (P202.ExponentialJacobiData.fiberDifferential S F p v (E.symm (Pi.single j 1))) i =
          fderiv ℝ (fun x : Euclidean n => (d (fiberExponential F p (E.symm x))).val)
            (E v) (Pi.single j 1) i

/-- Both definitions represent the same linear map of the original fibers
at every point of the open time-one domain. -/
def differentialEqGauss : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p), (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hd : d ∈ S.smoothStructure.val) (hp : p ∈ e.source)
      (hq : fiberExponential F p v ∈ d.source),
        P202.ExponentialJacobiData.fiberDifferential S F p v =
          P202.GaussData.fiberDifferential F p v e he hp d hd hq

/-- At zero, identify the target tangent space with the source using the
base-point equality and recover the identity on the original tangent fiber. -/
def fiberDifferentialZero : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (h : fiberExponential F p 0 = p) (w : TangentSpace S p),
      P202.ExponentialJacobiData.castTangent S h
        (P202.ExponentialJacobiData.fiberDifferential S F p 0 w) = w

end Specs.Geo0701.C0106
