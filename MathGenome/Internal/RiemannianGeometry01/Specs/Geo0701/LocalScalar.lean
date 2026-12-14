import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus

/-! Pointwise scalar operators for the smooth germs used in radial and
shifted-center comparison (GEO-07-01, C01.09, C04.01, C04.03). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0701.LocalScalar

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData
open scoped Topology

universe u

def differentialType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M),
    (M → ℝ) → (x : M) → TangentSpace S x →ₗ[ℝ] ℝ

/-- The differential is taken directly on the scalar germ at the point. -/
def differentialValue : differentialType :=
  fun S f x => scalarDerivative S f x

def smoothRepresentativeType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M),
    (M → ℝ) → M → Option (GlobalSmooth S)

/-- Choose a globally smooth function agreeing with the given function near
the evaluation point, when such a representative exists. -/
def smoothRepresentativeValue : smoothRepresentativeType := by
  classical
  exact fun S f x =>
    if h : ∃ u : GlobalSmooth S, u.val =ᶠ[𝓝 x] f then
      some (Classical.choose h)
    else none

def gradientType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → (M → ℝ) → (x : M) → TangentSpace S x

def gradientValue : gradientType := fun {_ _} _ {S} g f x =>
  match smoothRepresentativeValue S f x with
  | some u => (P202.ScalarData.gradient g u).val x
  | none => 0

def gradientDerivativeType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → (M → ℝ) → (x : M) →
      TangentSpace S x →ₗ[ℝ] TangentSpace S x

/-- Take the pointwise covariant derivative of the representative's smooth
gradient field. -/
def gradientDerivativeValue : gradientDerivativeType := fun {_ _} _ {S} g C f x =>
  match smoothRepresentativeValue S f x with
  | some u => pointDerivative C (P202.ScalarData.gradient g u).val x
  | none => 0

def hessianType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → (M → ℝ) → (x : M) →
      LinearMap.BilinForm ℝ (TangentSpace S x)

def hessianValue : hessianType := fun {_ _} _ {S} g C f x =>
  match smoothRepresentativeValue S f x with
  | some u => P202.ScalarData.hessian g C u x
  | none => 0

def laplacianType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    RiemannianMetric S → Connection (tangentBundle S) → (M → ℝ) → M → ℝ

def laplacianValue : laplacianType := fun {_ _} _ {S} g C f x =>
  match smoothRepresentativeValue S f x with
  | some u => P202.ScalarData.laplacian g C u x
  | none => 0

end Specs.Geo0701.LocalScalar
