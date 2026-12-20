import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalSpaceFormDevelopment

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.AttainableGerms

open Filter
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.LocalDevelopmentData
open P202.Geometry.GlobalSpaceFormDevelopment
open Specs.Geo0702.Holonomy.PartnerData (TangentIsometry Attainable)

universe u

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}

/-- The germ has value `y` and differential `A` over its source point. -/
def germHasCenterDataValue (a : GermSpace g h) (y : N)
    (A : TangentSpace S (germProjection a) ≃ₗ[ℝ] TangentSpace T y) : Prop :=
  ∃ f : LocalRepresentative g h, germProjection a ∈ f.domain ∧
    Germ.ofFun f.toFun = a.2.val ∧ HasCenterData f.toFun (germProjection a) y A

/-- Attainability uses the terminal data of the paired broken geodesics. -/
def isAttainableGermValue (I : TangentIsometry g h p q) (a : GermSpace g h) : Prop :=
  ∃ (y : N) (A : TangentIsometry g h (germProjection a) y),
    Attainable I (germProjection a) y A ∧ germHasCenterDataValue a y A.val

/-- The attainable germs form a subspace of the space of actual local-isometry germs. -/
def attainableGermSpaceValue (I : TangentIsometry g h p q) :=
  {a : GermSpace g h // isAttainableGermValue I a}

abbrev attainableGermTopologyValue (I : TangentIsometry g h p q) :
    TopologicalSpace (attainableGermSpaceValue I) :=
  TopologicalSpace.induced Subtype.val germTopology

def attainableGermProjectionValue {I : TangentIsometry g h p q}
    (a : attainableGermSpaceValue I) : M :=
  germProjection a.val

def GermHasCenterDataType := type_of% (@germHasCenterDataValue.{u})
def IsAttainableGermType := type_of% (@isAttainableGermValue.{u})
def AttainableGermSpaceType := type_of% (@attainableGermSpaceValue.{u})
def AttainableGermTopologyType := type_of% (@attainableGermTopologyValue.{u})
def AttainableGermProjectionType := type_of% (@attainableGermProjectionValue.{u})

/-- On a representative section the condition tests that representative's actual first jet. -/
def GermHasCenterDataSection : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (f : LocalRepresentative g h) (x : f.domain) (y : N)
    (A : TangentSpace S x.val ≃ₗ[ℝ] TangentSpace T y),
    germHasCenterDataValue (f.sectionMap x) y A ↔ HasCenterData f.toFun x.val y A

def AttainableGermProjectionContinuous : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}
    (I : TangentIsometry g h p q),
    @Continuous (attainableGermSpaceValue I) M (attainableGermTopologyValue I) _
      attainableGermProjectionValue

end Specs.Geo0702.Holonomy.AttainableGerms
