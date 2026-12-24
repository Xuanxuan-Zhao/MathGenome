import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.EnReduction
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Maxball
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Records
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Transverse
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.EnMotion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Infinitesimal
import Batteries.Tactic.OpenPrivate

open Filter Metric Set
open scoped Topology
open D12Complex (sphereCoordinate)

namespace YeChenII

open ClSectionSpec (sectionVectorField vectorFieldSection sphereVectorFieldEquiv)
open CoefficientSpec (sphereVectorIn)

open private exists_generic_in_ball from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Transverse

/-- The two extensions of the parameter disk give the same tangent at zero,
since they agree on the open parameter disk. -/
private theorem familyDerivative_eq_of_germ {F G : ℂ → DiskSpec.S → DiskSpec.S}
    (h : F =ᶠ[𝓝 0] G) :
    ClSectionSpec.familyDerivative F 0 = ClSectionSpec.familyDerivative G 0 := by
  funext p
  have hzero : F 0 = G 0 := h.self_of_nhds
  change deriv (fun t => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (F 0 p)) (F t p)) 0 =
    deriv (fun t => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (G 0 p)) (G t p)) 0
  rw [hzero]
  exact (h.fun_comp (fun f => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (G 0 p)) (f p))).deriv_eq

theorem parameterReduction : EnReductionSpec.parameterReduction_type := by
  classical
  intro d hd U hU hne hno
  obtain ⟨B, hBU⟩ := exists_parameterBall hd U hU hne hno
  obtain ⟨u, hu, hgu⟩ := exists_generic_in_ball (B := B) B.radius_pos B.ball_subset_chart
  let b : B.ball := ⟨u.val, hu⟩
  have hgb : ClHyperSpec.Generic (B.rat b) := hgu
  obtain ⟨R, _, _, _, _, hdata, hcard, _⟩ := basinRecords_exist B b hgb
  have hcard' : Fintype.card R.DataIndex = B.attracted.card :=
    Fintype.card_eq_nat_card.trans hcard
  obtain ⟨_, _, _, _, _, _, _, base, _, hbase, _, _, _, _, _, _, _, _, _, D, F, _,
    hF, _, _, hholomorphic, htransverse⟩ := transverseBasinDisk R hdata hcard'
  let f := R.toBasinCoordinates.rat base
  let G := fun t => (R.toBasinCoordinates.rat (ClInfconjSpec.basinDiskParameter D t)).val
  have hgerm : F =ᶠ[𝓝 0] G := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self D.radius_pos)] with t ht
    simpa only [G, ClInfconjSpec.basinDiskParameter, dite_eq_left ht] using hF t ht
  have htangent := familyDerivative_eq_of_germ hgerm
  rw [htangent] at hholomorphic htransverse
  obtain ⟨_, _, _, h, _, _, hcontinuous, hconjugacy, _, hFatou, ν, hdbar, M, _, hbounded⟩ :=
    constantBasinDataMotion D
  let Y := ClVelocitySpec.motionVelocity h
  let X := sectionVectorField Y
  have hsection : vectorFieldSection X = Y := sphereVectorFieldEquiv.right_inv Y
  have hchart c z : sphereVectorIn c X z = ClSectionSpec.sectionIn id c c Y z := by
    calc
      sphereVectorIn c X z = ClSectionSpec.sectionIn id c c (vectorFieldSection X) z :=
        (vectorFieldSection_in X c z).symm
      _ = ClSectionSpec.sectionIn id c c Y z :=
        congrArg (fun V => ClSectionSpec.sectionIn id c c V z) hsection
  have hX c : ContinuousOn (sphereVectorIn c X) (QcSpec.sourceCoordinateDomain univ c) := by
    simpa only [show sphereVectorIn c X = ClSectionSpec.sectionIn id c c Y from funext (hchart c)]
      using (hcontinuous c).continuousOn (s := QcSpec.sourceCoordinateDomain univ c)
  have hXF c : AnalyticOnNhd ℂ (sphereVectorIn c X)
      (QcSpec.sourceCoordinateDomain (DynSpec.fatouSet f) c) := by
    intro z hz
    have hp := hFatou ((sphereCoordinate c).symm z) hz.2 c
      ((sphereCoordinate c).map_target hz.1)
    rw [(sphereCoordinate c).right_inv hz.1] at hp
    exact hp.congr (Eventually.of_forall (fun w => (hchart c w).symm))
  have heq : ClSectionSpec.infinitesimalConjugacy f.val (vectorFieldSection X) =
      ClSectionSpec.familyDerivative G 0 := by
    rw [hsection]
    exact hconjugacy
  obtain ⟨hν, hνne⟩ := infinitesimalJuliaField hd f X ν (ClSectionSpec.familyDerivative G 0)
    hX hXF hdbar ⟨M, hbounded⟩ hholomorphic heq htransverse
  exact ⟨f, hBU _, hbase.2, ν, hν, hνne⟩

end YeChenII
