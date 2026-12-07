import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupProjectiveLineDegree
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDegreeTransportUnderIsomorphism
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.PointBlowupProjectiveLineDegree

open _root_.Specs.SchemeFoundations.PointBlowupProjectiveLineDegree
open _root_.Specs.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor renaming
  projectiveLineGeometryType → coordinateGeometryType,
  coordinateDivisorType → childCoordinateDivisorType
open _root_.Specs.SchemeFoundations.PointBlowupProjectiveLineCoordinateDivisor
  (polynomialGradingGeneratedInDegreeOneType)
open _root_.Specs.SchemeFoundations.CurveDegreeTransportUnderIsomorphism renaming
  curveDegreeTransportType → childCurveDegreeTransportType
open _root_.Specs.SchemeFoundations.SurfaceDivisorIntersection (IsCurveDegree)
open _root_.Specs.SchemeFoundations.ChowFirstChernAction
  (RationalSection IsSectionDivisor IsDivisorCycle)
open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open _root_.Specs.SchemeFoundations.ProjTwistingLine (twisting)
open LineBundleSpecs ChowCycleSpecs DivisorSpecs
open private degree_cut_eq_finsum pointDim_eq_zero_of_coheight_one ord_inv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private trivialSectionDivisor rationalSections_differ sectionDivisor_iso
  sectionDivisor_tensor sectionDivisor_scale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowFirstChernAction
open private order_eq_zero_of_localUnit from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

theorem projectiveLineGeometry_conditional
    (geometry : coordinateGeometryType.{u}) : projectiveLineGeometryType.{u} :=
  geometry

theorem coordinateDivisor_conditional
    (coordinate : childCoordinateDivisorType.{u}) : coordinateDivisorType.{u} :=
  coordinate

theorem curveDegreeTransport_conditional
    (transport : childCurveDegreeTransportType.{u}) : curveDegreeTransportType.{u} :=
  transport

private theorem cutCycle_sub {C : Scheme.{u}} [CompactSpace C]
    (A B : AlgebraicCycle C ℤ) : cutCycle 0 (A - B) = cutCycle 0 A - cutCycle 0 B := by
  ext x
  rfl

private theorem curveDegree_of_section {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian C] (q : C ⟶ Spec (CommRingCat.of k)) [IsProper q]
    (hd : topologicalKrullDim C = 1)
    (L : LineBundle C) (s : RationalSection L.val) (D : CartierDiv C) (W : WeilDiv C)
    (hD : IsSectionDivisor s D) (hW : IsDivisorCycle D W)
    (n : ℤ) (hn : n = degree q (cutCycle 0 W.val)) : IsCurveDegree q L.val n := by
  refine ⟨L.property, ⟨s, D, W, hD, hW⟩, ?_⟩
  intro t E V hE hV
  obtain ⟨a, ha⟩ := rationalSections_differ L s t
  have hcoeff := SchemeFoundations.ChowFirstChernAction.sectionChange L s t a ha D E W V hD hE hW hV
  have hprincipal : V - W ∈ PrincipalWeil C := ⟨a, congrFun hcoeff⟩
  have hz := SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves.principalCycleDegreeZero
    q hd (V - W) hprincipal
  change degree q (cutCycle 0 (V.val - W.val)) = 0 at hz
  rw [cutCycle_sub, map_sub, sub_eq_zero] at hz
  exact hn.trans hz.symm

private theorem structureModuleDegree {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian C] (q : C ⟶ Spec (CommRingCat.of k)) [IsProper q]
    (hd : topologicalKrullDim C = 1) : IsCurveDegree q (unit C) 0 := by
  obtain ⟨s, hs⟩ := trivialSectionDivisor C
  have hzero : IsDivisorCycle (0 : CartierDiv C) 0 := by
    intro x U hx a ha
    have h : equationClass x a = 1 := (ha ⟨x, hx⟩).symm
    exact (order_eq_zero_of_localUnit x a ((QuotientGroup.eq_one_iff a).mp h)).symm
  have hcut : cutCycle 0 ((0 : WeilDiv C).val) = 0 := by
    ext x
    rfl
  exact curveDegree_of_section q hd (LineBundles.trivialLineBundle C) s 0 0 hs hzero 0
    (by rw [hcut, map_zero])

/-- Rescale a nonzero dual section so that its evaluation against `s` is the unit section. -/
private theorem rationalDualSection {C : Scheme.{u}} [IsIntegral C]
    (L : LineBundle C) (s : RationalSection L.val) (D : CartierDiv C)
    (hD : IsSectionDivisor s D) :
    ∃ t : RationalSection (dual L.val), IsSectionDivisor t (-D) := by
  let N := LineBundles.dualLineBundle L
  obtain ⟨t⟩ := SchemeFoundations.ChowFirstChernAction.rationalSectionExists N
  obtain ⟨E, hE, _⟩ := SchemeFoundations.ChowFirstChernAction.sectionDivisorExists N t
  obtain ⟨v, hv⟩ := sectionDivisor_tensor hE hD
  obtain ⟨ev, _, hev⟩ := LineBundles.dualEvaluation C L.val L.property
  letI : IsIso ev := hev
  obtain ⟨w, hw⟩ := sectionDivisor_iso (asIso ev) hv
  obtain ⟨one, hone⟩ := trivialSectionDivisor C
  obtain ⟨a, ha⟩ := rationalSections_differ (LineBundles.trivialLineBundle C) one w
  have hsum : E + D = principalCartierHom C (Additive.ofMul a) := by
    simpa only [zero_add] using sectionDivisor_scale a ha hone hw
  let t' : RationalSection (dual L.val) :=
    ⟨(↑(a⁻¹) : C.functionField) • t.val, smul_ne_zero (a⁻¹).ne_zero t.property⟩
  obtain ⟨F, hF, _⟩ := SchemeFoundations.ChowFirstChernAction.sectionDivisorExists N t'
  have hscale := sectionDivisor_scale a⁻¹ (show t'.val = _ from rfl) hE hF
  change F = E + principalCartierHom C (-Additive.ofMul a) at hscale
  rw [map_neg, ← hsum] at hscale
  have hneg : E + -(E + D) = -D := by abel
  rw [hneg] at hscale
  exact ⟨t', hscale ▸ hF⟩

private theorem divisorCycle_neg {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    {D : CartierDiv C} {W : WeilDiv C} (hW : IsDivisorCycle D W) :
    IsDivisorCycle (-D) (-W) := by
  intro x U hx a ha
  have hInv : HasEquation D U a⁻¹ := by
    intro y
    let t : CartierFiber C y.val := D.toMul.val ⟨y.val, trivial⟩
    have h : t⁻¹ = equationClass y.val a := ha y
    exact (inv_inv t).symm.trans ((congrArg Inv.inv h).trans (map_inv _ a).symm)
  change -W.val x = Scheme.ord a.val x
  rw [hW x U hx a⁻¹ hInv]
  have he := ord_inv a.val a.ne_zero x
  change Scheme.ord (a.val)⁻¹ x = _ at he
  rw [Units.val_inv_eq_inv_val, he, neg_neg]

theorem projectiveLineDegrees_conditional
    (geometry : coordinateGeometryType.{u}) (coordinate : childCoordinateDivisorType.{u})
    (generated : polynomialGradingGeneratedInDegreeOneType.{u}) : projectiveLineDegreesType.{u} := by
  classical
  intro k _ _ S A hA P
  have hgeom : IsIntegral P.left ∧ IsNoetherian P.left ∧ topologicalKrullDim P.left = 1 := by
    exact Eq.mp (congrArg (fun Q : Over S ↦
      IsIntegral Q.left ∧ IsNoetherian Q.left ∧ topologicalKrullDim Q.left = 1) hA) (geometry k)
  obtain ⟨hI, hN, hd⟩ := hgeom
  refine ⟨hI, hN, ?_⟩
  letI := hI
  letI := hN
  have hp : IsProper (projectiveSpace S 1).hom := SchemeFoundations.ProperProjectiveSpace.isProper S 1
  letI : IsProper P.hom := Eq.mp (congrArg (fun Q : Over S ↦ IsProper Q.hom) hA) hp
  obtain ⟨_, _, _, z, s, D, W, _, _, _, hres, _, hD, hW, hcoeff⟩ := coordinate A hA
  let L : LineBundle P.left :=
    ⟨twisting S A.algebra, (SchemeFoundations.ProjTwistingLine.construction S A.algebra (generated A)).1⟩
  obtain ⟨t, ht⟩ := rationalDualSection L s D hD
  have hsupport : (-W).val.support ⊆ {x | HasDimension (pointDim x) 0} := by
    intro x hx
    exact ⟨le_rfl, pointDim_eq_zero_of_coheight_one hd ((-W).property hx)⟩
  have hdeg : (-1 : ℤ) = degree P.hom (cutCycle 0 (-W).val) := by
    rw [degree_cut_eq_finsum P.hom (-W).val hsupport]
    rw [finsum_eq_single _ z (fun x hx ↦ by
      change _ * -W.val x = 0
      rw [hcoeff x, ite_eq_right hx, neg_zero, mul_zero])]
    change (-1 : ℤ) = (P.hom.residueDegree z : ℤ) * -W.val z
    rw [hres, hcoeff z, ite_eq_left rfl]
    norm_num
  exact ⟨curveDegree_of_section P.hom hd (LineBundles.dualLineBundle L) t (-D) (-W)
    ht (divisorCycle_neg hW) (-1) hdeg, structureModuleDegree P.hom hd⟩

end

end SchemeFoundations.PointBlowupProjectiveLineDegree

universe v8_closure_d915086d414b1583_u0
theorem _root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«coordinateDivisor» : _root_.«Specs».«SchemeFoundations».«PointBlowupProjectiveLineDegree».«coordinateDivisorType».{v8_closure_d915086d414b1583_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«coordinateDivisor_conditional».{v8_closure_d915086d414b1583_u0} (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineCoordinateDivisor».«coordinateDivisor».{v8_closure_d915086d414b1583_u0})
theorem _root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«curveDegreeTransport» : _root_.«Specs».«SchemeFoundations».«PointBlowupProjectiveLineDegree».«curveDegreeTransportType».{v8_closure_d915086d414b1583_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«curveDegreeTransport_conditional».{v8_closure_d915086d414b1583_u0} (@_root_.«SchemeFoundations».«CurveDegreeTransportUnderIsomorphism».«curveDegreeTransport».{v8_closure_d915086d414b1583_u0})
theorem _root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineDegrees» : _root_.«Specs».«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineDegreesType».{v8_closure_d915086d414b1583_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineDegrees_conditional».{v8_closure_d915086d414b1583_u0} (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineCoordinateDivisor».«projectiveLineGeometry».{v8_closure_d915086d414b1583_u0}) (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineCoordinateDivisor».«coordinateDivisor».{v8_closure_d915086d414b1583_u0}) (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineCoordinateDivisor».«polynomialGradingGeneratedInDegreeOne».{v8_closure_d915086d414b1583_u0})
theorem _root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineGeometry» : _root_.«Specs».«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineGeometryType».{v8_closure_d915086d414b1583_u0} :=
  @_root_.«SchemeFoundations».«PointBlowupProjectiveLineDegree».«projectiveLineGeometry_conditional».{v8_closure_d915086d414b1583_u0} (@_root_.«SchemeFoundations».«PointBlowupProjectiveLineCoordinateDivisor».«projectiveLineGeometry».{v8_closure_d915086d414b1583_u0})
