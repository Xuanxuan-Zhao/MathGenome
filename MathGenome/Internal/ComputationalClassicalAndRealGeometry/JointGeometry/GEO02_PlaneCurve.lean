import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PlaneCurve
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PlaneHypersurfaceTwistSequence
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

universe u

namespace JointGeometry.PlaneCurve

open private pullback_frame_bijective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

open Specs.JointGeometry.PlaneCurve

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev Data : DataType.{u} := @Specs.JointGeometry.PlaneCurve.Data
abbrev ideal : IdealType.{u} := @Specs.JointGeometry.PlaneCurve.ideal
abbrev scheme : SchemeType.{u} := @Specs.JointGeometry.PlaneCurve.scheme
abbrev inclusion : InclusionType.{u} := @Specs.JointGeometry.PlaneCurve.inclusion
abbrev structureMap : StructureMapType.{u} := @Specs.JointGeometry.PlaneCurve.structureMap
abbrev IsSmooth : CurvePropertyType.{u} := @Specs.JointGeometry.PlaneCurve.IsSmooth
abbrev IsGeometricallyIntegral : CurvePropertyType.{u} := @Specs.JointGeometry.PlaneCurve.IsGeometricallyIntegral
abbrev ClosedPoint : ClosedPointType.{u} := @Specs.JointGeometry.PlaneCurve.ClosedPoint
abbrev localRing : PointRingType.{u} := @Specs.JointGeometry.PlaneCurve.localRing
abbrev residueField : PointRingType.{u} := @Specs.JointGeometry.PlaneCurve.residueField
abbrev residueScalars : ResidueScalarsType.{u} := @Specs.JointGeometry.PlaneCurve.residueScalars
abbrev functionField : FunctionFieldType.{u} := @Specs.JointGeometry.PlaneCurve.functionField
abbrev standardOpen : StandardOpenType.{u} := @Specs.JointGeometry.PlaneCurve.standardOpen
abbrev modelInclusion : ModelInclusionType.{u} := @Specs.JointGeometry.PlaneCurve.modelInclusion
abbrev twist : TwistType.{u} := @Specs.JointGeometry.PlaneCurve.twist
abbrev ambientFrame : AmbientFrameType.{u} := @Specs.JointGeometry.PlaneCurve.ambientFrame
abbrev modelOpen : ModelOpenType.{u} := @Specs.JointGeometry.PlaneCurve.modelOpen
abbrev chartFrame : ChartFrameType.{u} := @Specs.JointGeometry.PlaneCurve.chartFrame
abbrev chartCoefficient : ChartCoefficientType.{u} := @Specs.JointGeometry.PlaneCurve.chartCoefficient
abbrev Jet : JetType.{u} := @Specs.JointGeometry.PlaneCurve.Jet
abbrev localJet : LocalJetType.{u} := @Specs.JointGeometry.PlaneCurve.localJet
abbrev jet : GlobalJetType.{u} := @Specs.JointGeometry.PlaneCurve.jet

theorem comparison_exists : ComparisonExists.{u} := by
  intro k _
  exact SchemeFoundations.ProjectiveTwistCohomology.projectiveComparison (.of k) 2

theorem integral_of_geometricallyIntegral : IntegralOfGeometricallyIntegral.{u} := by
  intro k _ C h
  let : GeometricallyIntegral (structureMap C) := h
  exact GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)

theorem inclusion_closed : InclusionClosed.{u} := by
  intro k _ C
  exact SchemeFoundations.ProjHomogeneousQuotients.closedImmersion (ideal C)

theorem modelInclusion_over_base : ModelInclusionOverBase.{u} := by
  intro k _ C M
  exact SchemeFoundations.PlaneHypersurfaceTwistSequence.immersion_over_base (ideal C) M

theorem modelOpen_eq_standardOpen : ModelOpenEq.{u} := by
  intro k _ C M i
  change (inclusion C ≫ M.C.compare.hom) ⁻¹ᵁ _ = _
  rw [Scheme.Hom.comp_preimage,
    Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence.chart_preimage]
  rfl

private theorem restrictModule_self {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) :
    Specs.SchemeFoundations.ProjTwistingLine.restrictModule (le_rfl : U ≤ U) s = s := by
  have hId : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  unfold Specs.SchemeFoundations.ProjTwistingLine.restrictModule
  rw [hId, M.presheaf.map_id]
  rfl

theorem chartFrame_bijective : FrameBijective.{u} := by
  intro k _ C M m i
  have h := pullback_frame_bijective (modelInclusion C M) (ambientFrame M m i)
    (M.T.isFrame i m) (W := modelOpen C M i) le_rfl
  change Function.Bijective (fun a : Γ(scheme C, modelOpen C M i) =>
    a • Specs.SchemeFoundations.ProjTwistingLine.restrictModule
      (le_rfl : modelOpen C M i ≤ modelOpen C M i) (chartFrame C M m i)) at h
  simpa only [restrictModule_self] using h

theorem chartCoefficient_smul_frame : CoefficientSpec.{u} := by
  intro k _ C M m i s
  exact Function.rightInverse_invFun (chartFrame_bijective C M m i).surjective s

end JointGeometry.PlaneCurve
