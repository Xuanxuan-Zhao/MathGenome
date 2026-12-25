import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RelativeTowers
import MathGenome.Internal.D07.Ch15.DegreeObstruction
import Mathlib.FieldTheory.IntermediateField.Algebraic

namespace JointGeometry.RelativeTowers

open D07.Ch15.StraightedgeCompass
open Specs.D07.Ch15.ConstructibleDefinition
open Specs.JointGeometry.RelativeTowers
open IntermediateField

universe v

theorem projection_axis_criterion : ProjectionAxisCriterion := by
  intro P a
  constructor
  · rintro ⟨p, hp, hfst | hsnd⟩
    · exact hfst ▸ constructible_project_fst P p hp
    · exact hsnd ▸ constructible_snd_real (p := p) hp
  · intro ha
    exact ⟨(a, 0), ha, Or.inl rfl⟩

theorem axis_coordinate_criterion : AxisCoordinateCriterion :=
  D07.Ch15.QuadraticTowerIff.real_criterion

theorem obtainable_coordinate_criterion : ObtainableCoordinateCriterion := by
  intro P a
  exact (projection_axis_criterion P a).trans (axis_coordinate_criterion P a)

theorem common_tower_criterion : CommonTowerCriterion :=
  D07.Ch15.QuadraticTowerIff.common_tower_criterion

theorem point_criterion : PointCriterion :=
  D07.Ch15.QuadraticTowerIff.point_criterion

theorem normal_closure_criterion : NormalClosureCriterion.{v} := by
  intro P a ha Ω _ _ _
  exact (projection_axis_criterion P a).trans
    (D07.Ch15.NormalClosureCriterion.geometric_normal_closure_criterion P a ha Ω)

private theorem tower_integral {K M : IntermediateField ℚ ℝ}
    (h : QuadraticTower K M) : K ≤ M ∧ ∀ a ∈ M, IsIntegral K a := by
  induction h with
  | base =>
    exact ⟨le_rfl, fun a ha => isIntegral_algebraMap (x := (⟨a, ha⟩ : K))⟩
  | @step L _ E hfin _ ih =>
    obtain ⟨hKL, hL⟩ := ih
    let L' := extendScalars hKL
    let : Algebra.IsIntegral K L' :=
      ⟨fun x => IntermediateField.coe_isIntegral_iff.mp (hL x x.property)⟩
    let : FiniteDimensional L E := hfin
    constructor
    · exact hKL.trans (fun _ hx => E.algebraMap_mem (⟨_, hx⟩ : L))
    · intro a ha
      have hLa : IsIntegral L' a := by
        change IsIntegral L a
        exact IntermediateField.coe_isIntegral_iff.mpr
          (Algebra.IsIntegral.isIntegral (⟨a, ha⟩ : E))
      exact isIntegral_trans (A := L') a hLa

theorem necessary_degree : NecessaryDegree := by
  intro P a ha
  obtain ⟨M, hM, haM⟩ := (axis_coordinate_criterion P a).mp ha
  have hIntegral := (tower_integral hM).2 a haM
  exact ⟨hIntegral, D07.Ch15.DegreeObstruction.geometric_necessary_degree P a hIntegral ha⟩

theorem degree_four_counterexample : DegreeFourCounterexample := by
  obtain ⟨a, _, _, ha⟩ := D07.Ch15.DegreeObstruction.converse_fails_degree_four
  exact ⟨a, ha⟩

end JointGeometry.RelativeTowers
