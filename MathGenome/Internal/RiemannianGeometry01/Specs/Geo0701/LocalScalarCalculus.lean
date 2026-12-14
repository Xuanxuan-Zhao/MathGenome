import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalar
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Scalar calculus for smooth germs in the boundaryless P202 manifold model. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0701.LocalScalarCalculus

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurveConnectionData
open Specs.Geo0701.LocalScalar
open Filter Set
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- A scalar function can be smooth near a point even if it is nonsmooth elsewhere. -/
abbrev SmoothAt (f : M → ℝ) (x : M) :=
  SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val f x

def exists_representativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (f : M → ℝ) (U : Set M), IsOpen U →
    (∀ x ∈ U, SmoothAt (S := S) f x) →
    ∀ x ∈ U, ∃ v : GlobalSmooth S, v.val =ᶠ[𝓝 x] f

def representative_calculusType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (x : M) (v : GlobalSmooth S), v.val =ᶠ[𝓝 x] f →
    differentialValue S f x = scalarDerivative S v.val x ∧
    gradientValue g f x = (P202.ScalarData.gradient g v).val x ∧
    gradientDerivativeValue g C f x = pointDerivative C (P202.ScalarData.gradient g v).val x ∧
    hessianValue g C f x = P202.ScalarData.hessian g C v x ∧
    laplacianValue g C f x = P202.ScalarData.laplacian g C v x

def scalar_identitiesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (x : M), SmoothAt (S := S) f x →
    (∀ v, pairing g x (gradientValue g f x) v = differentialValue S f x v) ∧
    (∀ v w, hessianValue g C f x v w =
      pairing g x (gradientDerivativeValue g C f x v) w) ∧
    laplacianValue g C f x = P202.ScalarData.metricTrace g x (hessianValue g C f x) ∧
    (IsLeviCivita g C → ∀ v w, hessianValue g C f x v w = hessianValue g C f x w v)

def hessian_covariantType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (x : M) (v : GlobalSmooth S), v.val =ᶠ[𝓝 x] f →
    ∀ (X Y : Field S), hessianValue g C f x (X.val x) (Y.val x) =
      pairing g x ((C.cov X (P202.ScalarData.gradient g v)).val x) (Y.val x)

def curve_gradientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (c : ℝ → M) (J : Set ℝ) (t : ℝ), t ∈ J → SmoothAt (S := S) f (c t) →
    ∀ v : TangentSpace S (c t), HasVelocityWithinAt S c J t v →
    HasCovariantDerivativeWithinAt C c (fun s => gradientValue g f (c s)) J t
      (gradientDerivativeValue g C f (c t) v)

def curve_gradient_eqType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (c : ℝ → M) (J : Set ℝ) (t : ℝ), t ∈ J → UniqueDiffWithinAt ℝ J t →
    SmoothAt (S := S) f (c t) →
    ∀ v : TangentSpace S (c t), HasVelocityWithinAt S c J t v →
    covariantDerivativeWithin C c (fun s => gradientValue g f (c s)) J t =
      gradientDerivativeValue g C f (c t) v

def curve_first_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (f : M → ℝ) (c : ℝ → M) (J : Set ℝ) (t : ℝ), SmoothAt (S := S) f (c t) →
    ∀ v : TangentSpace S (c t), HasVelocityWithinAt S c J t v →
    HasDerivWithinAt (f ∘ c) (differentialValue S f (c t) v) J t

/-- The within derivative gives both the interior and one-sided formulas.
The velocity is the actual within velocity and has zero covariant acceleration. -/
def geodesic_second_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsMetricCompatible g C →
    ∀ (f : M → ℝ) (c : ℝ → M) (J : Set ℝ) (v : ∀ s, TangentSpace S (c s))
      (t : ℝ), t ∈ J → UniqueDiffOn ℝ J →
      (∀ s ∈ J, SmoothAt (S := S) f (c s)) →
      (∀ s ∈ J, HasVelocityWithinAt S c J s (v s)) →
      HasCovariantDerivativeWithinAt C c v J t 0 →
      HasDerivWithinAt (fun s => derivWithin (f ∘ c) J s)
        (hessianValue g C f (c t) (v t) (v t)) J t

def geodesic_derivativesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsMetricCompatible g C →
    ∀ (f : M → ℝ) (J : Set ℝ) (q : ℝ → P202.GeodesicData.Phase S),
      IsOpen J → P202.GeodesicData.IsGeodesicOn S C J q →
      (∀ s ∈ J, SmoothAt (S := S) f (q s).1) →
      ∀ t ∈ J,
      HasDerivAt (fun s => f (q s).1) (differentialValue S f (q t).1 (q t).2) t ∧
      HasDerivAt (deriv (fun s => f (q s).1))
        (hessianValue g C f (q t).1 (q t).2 (q t).2) t

def add_constantType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (f : M → ℝ)
    (x : M) (a : ℝ), SmoothAt (S := S) f x →
    differentialValue S (fun y => f y + a) x = differentialValue S f x ∧
    hessianValue g C (fun y => f y + a) x = hessianValue g C f x

def differential_eq_zero_of_local_extremumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (f : M → ℝ) (x : M), SmoothAt (S := S) f x →
    IsLocalExtr f x → differentialValue S f x = 0

end Specs.Geo0701.LocalScalarCalculus
