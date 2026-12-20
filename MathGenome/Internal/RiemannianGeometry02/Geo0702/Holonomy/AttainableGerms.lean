import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.AttainableGerms

set_option autoImplicit false

noncomputable section

namespace Geo0702

open Filter
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.LocalDevelopmentData
open P202.Geometry.GlobalSpaceFormDevelopment
open Specs.Geo0702.Holonomy.AttainableGerms

abbrev GermHasCenterData := @germHasCenterDataValue
abbrev IsAttainableGerm := @isAttainableGermValue
abbrev AttainableGermSpace := @attainableGermSpaceValue
abbrev attainableGermProjection := @attainableGermProjectionValue

universe u

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T} {p : M} {q : N}

instance attainableGermTopology (I : TangentIsometry g h p q) :
    TopologicalSpace (AttainableGermSpace I) :=
  attainableGermTopologyValue I

@[simp] theorem germHasCenterData_section_iff
    (f : LocalRepresentative g h) (x : f.domain) (y : N)
    (A : TangentSpace S x.val ≃ₗ[ℝ] TangentSpace T y) :
    GermHasCenterData (f.sectionMap x) y A ↔ HasCenterData f.toFun x.val y A := by
  constructor
  · rintro ⟨k, _, hGerm, hData⟩
    change Germ.ofFun k.toFun = Germ.ofFun f.toFun at hGerm
    exact hasCenterData_congr_germ hData (Germ.coe_eq.mp hGerm)
  · intro hData
    exact ⟨f, x.property, rfl, hData⟩

theorem attainableGermProjection_continuous (I : TangentIsometry g h p q) :
    Continuous (attainableGermProjection (I := I)) :=
  projection_continuous.comp continuous_induced_dom

end Geo0702
