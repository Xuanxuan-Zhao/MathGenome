import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient

open MeasureTheory Filter

noncomputable section

namespace YeChenII

@[inherit_doc CoefficientSpec.PlaneCoefficient]
abbrev PlaneCoefficient := @CoefficientSpec.PlaneCoefficient

@[inherit_doc CoefficientSpec.SphereCoefficient]
abbrev SphereCoefficient := @CoefficientSpec.SphereCoefficient

@[inherit_doc CoefficientSpec.beltramiChange]
abbrev beltramiChange := @CoefficientSpec.beltramiChange

@[inherit_doc CoefficientSpec.beltramiPullValue]
abbrev beltramiPullValue := @CoefficientSpec.beltramiPullValue

@[inherit_doc CoefficientSpec.vectorPullValue]
abbrev vectorPullValue := @CoefficientSpec.vectorPullValue

@[inherit_doc CoefficientSpec.planeBeltramiPull]
abbrev planeBeltramiPull := @CoefficientSpec.planeBeltramiPull

abbrev planeVectorPull := @CoefficientSpec.planeVectorPull

@[inherit_doc CoefficientSpec.sphereCoefficientIn]
abbrev sphereCoefficientIn := @CoefficientSpec.sphereCoefficientIn

@[inherit_doc CoefficientSpec.SphereVectorField]
abbrev SphereVectorField := @CoefficientSpec.SphereVectorField

namespace SphereVectorField

abbrev mk := CoefficientSpec.SphereVectorField.mk
abbrev finite := CoefficientSpec.SphereVectorField.finite
abbrev atInfinity := CoefficientSpec.SphereVectorField.atInfinity

end SphereVectorField

abbrev sphereVectorIn := @CoefficientSpec.sphereVectorIn

@[inherit_doc CoefficientSpec.planeSphereBeltramiFactor]
abbrev planeSphereBeltramiFactor := @CoefficientSpec.planeSphereBeltramiFactor

@[inherit_doc CoefficientSpec.planeSphereBeltramiPull]
abbrev planeSphereBeltramiPull := @CoefficientSpec.planeSphereBeltramiPull

abbrev planeSphereVectorPull := @CoefficientSpec.planeSphereVectorPull

@[inherit_doc CoefficientSpec.sphereVectorPull]
abbrev sphereVectorPull := @CoefficientSpec.sphereVectorPull

@[inherit_doc CoefficientSpec.sphereBeltramiFactor]
abbrev sphereBeltramiFactor := @CoefficientSpec.sphereBeltramiFactor

@[inherit_doc CoefficientSpec.sphereBeltramiPull]
abbrev sphereBeltramiPull := @CoefficientSpec.sphereBeltramiPull

@[inherit_doc CoefficientSpec.weightedCoefficientPull]
abbrev weightedCoefficientPull := @CoefficientSpec.weightedCoefficientPull

@[inherit_doc CoefficientSpec.planeCoefficientPull]
abbrev planeCoefficientPull := @CoefficientSpec.planeCoefficientPull

abbrev planeSphereCoefficientPull := @CoefficientSpec.planeSphereCoefficientPull

abbrev sphereCoefficientPull := @CoefficientSpec.sphereCoefficientPull

abbrev planeCoefficientInvariant := @CoefficientSpec.planeCoefficientInvariant

abbrev sphereCoefficientInvariant := @CoefficientSpec.sphereCoefficientInvariant

@[inherit_doc CoefficientSpec.CoefficientNormalized]
abbrev CoefficientNormalized := @CoefficientSpec.CoefficientNormalized

@[inherit_doc CoefficientSpec.PlaneCoefficientRegular]
abbrev PlaneCoefficientRegular := @CoefficientSpec.PlaneCoefficientRegular

@[inherit_doc CoefficientSpec.SphereCoefficientRegular]
abbrev SphereCoefficientRegular := @CoefficientSpec.SphereCoefficientRegular

@[inherit_doc CoefficientSpec.CoefficientTendstoLocallyL1]
abbrev CoefficientTendstoLocallyL1 := @CoefficientSpec.CoefficientTendstoLocallyL1

@[inherit_doc CoefficientSpec.PlaneRegularPatch]
abbrev PlaneRegularPatch := @CoefficientSpec.PlaneRegularPatch

@[inherit_doc CoefficientSpec.SphereRegularPatch]
abbrev SphereRegularPatch := @CoefficientSpec.SphereRegularPatch

theorem weightedCoefficientPull_ae : CoefficientSpec.weightedCoefficientPull_ae_type := by
  intro A B _ _ m n f a hf ha hs h ν v hv
  refine (AEEqFun.coeFn_mk _ _).trans ?_
  have he : ∀ᵐ z ∂m, a z ≠ 0 → ν (f z) = v (f z) :=
    (ae_restrict_iff' hs).mp (hv.comp_tendsto h.tendsto_ae)
  filter_upwards [he] with z hz
  by_cases ha' : a z = 0
  · simp [ha']
  · rw [hz ha']

end YeChenII
