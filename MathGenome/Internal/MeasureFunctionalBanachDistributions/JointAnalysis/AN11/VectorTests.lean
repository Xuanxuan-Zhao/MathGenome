import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTests

noncomputable section
open Bornology
namespace JointAnalysis.AN11.VectorTests

abbrev Distribution : VectorTestsSpec.DistributionType := VectorTestsSpec.DistributionValue
abbrev Tempered : VectorTestsSpec.TemperedType := VectorTestsSpec.TemperedValue

/-- The existing topology on both spaces uses all von Neumann bounded test sets. -/
abbrev boundedTopology : VectorTestsSpec.boundedTopologyType :=
  VectorTestsSpec.boundedTopologyValue

abbrev P : VectorTestsSpec.PType := VectorTestsSpec.PValue

/-- Words index successive coordinate derivatives, with the outermost first. -/
abbrev SmoothOn : VectorTestsSpec.SmoothOnType := VectorTestsSpec.SmoothOnValue

theorem P_apply : VectorTestsSpec.P_applyType := by
  intro A _ _ _ E _ _ _ _ _ H hH q hq T
  apply Seminorm.iSup_apply
  apply Seminorm.bddAbove_range_iff.mpr
  intro S
  let p := q.comp S.toLinearMap
  have hp : Continuous p := hq.comp S.continuous
  obtain ⟨r, hr, h⟩ := (hH (Seminorm.ball_mem_nhds hp zero_lt_one)).exists_pos
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℂ r
  specialize h a ha.le
  rw [Seminorm.smul_ball_zero (norm_pos_iff.mp (hr.trans ha)), mul_one] at h
  refine ⟨‖a‖, Set.forall_mem_range.mpr fun x => ?_⟩
  exact (p.mem_ball_zero.mp (h x.property)).le

@[simp] theorem P_empty {A : Type} {E : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (q : Seminorm ℂ E) (hq : Continuous q) (T : A →L[ℂ] E) :
    P (∅ : Set A) (isVonNBounded_empty ℂ A) q hq T = 0 := by
  exact (P_apply ∅ (isVonNBounded_empty ℂ A) q hq T).trans (Real.iSup_of_isEmpty _)

end JointAnalysis.AN11.VectorTests
