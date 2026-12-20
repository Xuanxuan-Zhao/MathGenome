import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LocalSpaceFormDevelopment

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.Rigidity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.LocalDevelopmentData
open Set Filter
open scoped Topology

universe u

def RestrictLocalIsometry : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {f : X → Y} {U V : Set X}, IsLocalIsometryOn g h f U →
    IsOpen V → V ⊆ U → IsLocalIsometryOn g h f V

/-- The germ at an interior point is determined by its value and differential.
The common differential is an intrinsic tangent equivalence. -/
def GermIffCenterData : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {f k : X → Y} {U V : Set X} {x : X},
    IsLocalIsometryOn g h f U → IsLocalIsometryOn g h k V →
    x ∈ U → x ∈ V →
    (f =ᶠ[𝓝 x] k ↔
      ∃ (y : Y) (A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y),
        HasCenterData f x y A ∧ HasCenterData k x y A)

/-- Agreement on a neighborhood propagates to every germ on the common domain. -/
def GermRigidityOn : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {f k : X → Y} {U : Set X} {x : X},
    IsLocalIsometryOn g h f U → IsLocalIsometryOn g h k U →
    IsPreconnected U → x ∈ U → f =ᶠ[𝓝 x] k →
    ∀ z ∈ U, f =ᶠ[𝓝 z] k

/-- A common value and differential at one point determine the map on the
entire connected open domain. -/
def EqOnOfCenterData : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {f k : X → Y} {U : Set X} {x : X} {y : Y}
    {A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y},
    IsLocalIsometryOn g h f U → IsLocalIsometryOn g h k U →
    IsPreconnected U → x ∈ U →
    HasCenterData f x y A → HasCenterData k x y A → EqOn f k U

def GlobalEqOfGerm : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold n .euclidean Y}
    [PreconnectedSpace X] {g : RiemannianMetric S} {h : RiemannianMetric T}
    {f k : X → Y} {x : X}, IsLocalIsometry g h f → IsLocalIsometry g h k →
    f =ᶠ[𝓝 x] k → f = k

end Specs.Geo0702.Holonomy.Rigidity
