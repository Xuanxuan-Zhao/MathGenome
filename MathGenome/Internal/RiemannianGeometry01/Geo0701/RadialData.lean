import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates

open scoped BigOperators
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData P202.ExponentialJacobiData

namespace Geo0701.RadialData

universe u

noncomputable section

abbrev timeDomain := @Geo0701Specs.RadialData.timeDomain
abbrev minimizingTimes := @Geo0701Specs.RadialData.minimizingTimes
abbrev cutTime := @Geo0701Specs.RadialData.cutTime
abbrev precutDomain := @Geo0701Specs.RadialData.precutDomain
abbrev angularSpace := @Geo0701Specs.RadialData.angularSpace
abbrev angularDifferential := @Geo0701Specs.RadialData.angularDifferential
abbrev angularMetric := @Geo0701Specs.RadialData.angularMetric
abbrev NormalJacobiSystem := @Geo0701Specs.RadialData.NormalJacobiSystem
abbrev shapeOperator := @Geo0701Specs.RadialData.shapeOperator
abbrev radialDensity := @Geo0701Specs.RadialData.radialDensity
abbrev sphereMeasure := @Geo0701Specs.RadialData.sphereMeasure
abbrev initialFrame := @Geo0701Specs.RadialData.initialFrame
abbrev angularDifferentialAlong := @Geo0701Specs.RadialData.angularDifferentialAlong

theorem radialIdentity : Geo0701Specs.RadialData.radialIdentityType.{u} := by
  intro n M _ S g C F hF p v t ht
  exact P202.Geometry.ExponentialNormalCoordinates.radial_identity_at C F hF p v.val t ht

theorem angularMetric_apply : Geo0701Specs.RadialData.angularMetric_applyType.{u} := by
  intro n M _ S g F p v t _ X Y
  simp only [Geo0701Specs.RadialData.angularMetric, Geo0701Specs.RadialData.angularDifferential,
    LinearMap.BilinForm.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, P202.ConstantCurvaturePolarData.polarDifferential,
    zero_smul, zero_add]

private theorem pairing_cast {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) {p q : M}
    (hpq : p = q) (X Y : TangentSpace S p) :
    pairing g q (castTangent S hpq X) (castTangent S hpq Y) = pairing g p X Y := by
  subst q
  rfl

theorem angularMetric_along : Geo0701Specs.RadialData.angularMetric_alongType.{u} := by
  intro n M _ S g C F _ p v t _ h X Y
  exact (pairing_cast g h (angularDifferential g F p v t X)
    (angularDifferential g F p v t Y)).symm

theorem initialFrame_orthonormal : Geo0701Specs.RadialData.initialFrame_orthonormalType.{u} := by
  intro n M _ S g C R F p v hF D hD
  let w : Phase S := ⟨p, v.val⟩
  have h0 : 0 ∈ (F.interval w).carrier := (hF w).1
  have hw : F.curve w 0 = w := (hF w).2.1
  let E := initialIdentification S C F hF p v.val
  have hE (z : Phase S) (hz : z = w) :
      castTangent S (congrArg Sigma.fst hz).symm v.val = z.2 := by
    subst z
    rfl
  have hEv : E v.val = (F.curve w 0).2 := hE _ hw
  have hpair (x y : TangentSpace S p) :
      pairing g (F.curve w 0).1 (E x) (E y) = pairing g p x y :=
    pairing_cast g (congrArg Sigma.fst hw).symm x y
  have hinitial (x : Euclidean (n - 1)) : E (initialFrame hF D x) = D.frame 0 x :=
    E.apply_symm_apply _
  constructor
  · intro x y
    rw [← hpair, hinitial, hinitial]
    exact hD.1 0 h0 x y
  · ext X
    change (∃ x, initialFrame hF D x = X) ↔ pairing g p X v.val = 0
    rw [← hpair, hEv, ← hD.2 0 h0]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, (hinitial x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, E.injective ((hinitial x).trans hx)⟩

end

end Geo0701.RadialData
