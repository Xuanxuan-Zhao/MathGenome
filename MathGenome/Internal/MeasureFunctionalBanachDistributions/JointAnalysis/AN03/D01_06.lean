import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.DyadicIntervals
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.SequenceDuals
import MathGenome.Internal.RealAnalysis.D11.Ch06.ScalarIntegral

noncomputable section
open MeasureTheory Set Filter ExpandedFA.P1.C01SequenceSpaces ExpandedFA.FunctionSpaces.SequenceDuals
open scoped ENNReal Topology unitInterval
namespace JointAnalysis.AN03.D01_06
open UnitVolume DyadicIntervals D01_04 Specs.JointAnalysis.AN03.D01_06

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
variable {𝕜 : Type} [RCLike 𝕜]

private theorem weighted (L : SequenceC0 𝕜 →L[𝕜] 𝕜) (k : ℕ) :
    (lebesgueVolume (J k)).toReal • L (values 𝕜 k) = L (c0Coordinate 𝕜 k) := by
  rw [volume_J, ENNReal.toReal_ofReal (by positivity), values, map_smul,
    smul_eq_mul, RCLike.real_smul_eq_coe_mul, ← mul_assoc]
  rw [RCLike.ofReal_pow, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat,
    ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_pow, one_mul]

private theorem test_integrable (L : SequenceC0 𝕜 →L[𝕜] 𝕜) :
    Integrable (fun x => L (exampleFunction 𝕜 x)) lebesgueVolume := by
  let v := fun k => L (values 𝕜 k)
  have he : (fun x => L (exampleFunction 𝕜 x)) = step v := by
    funext x
    change L (step (values 𝕜) x) = _
    by_cases hx : 0 < (x : I).val
    · obtain ⟨k,hk⟩ := mem_iUnion.mp (show x ∈ ⋃ i, J i by rw [union_J]; exact hx)
      rw [step_mem _ hk, step_mem _ hk]
    · have hz : x = (0 : I) := Subtype.ext (le_antisymm (le_of_not_gt hx) (x : I).property.1)
      rw [hz, step_zero, step_zero]
      exact L.map_zero
  rw [he]
  refine ⟨(stronglyMeasurable_step v).aestronglyMeasurable, ?_⟩
  have h := norm_integral v MeasurableSet.univ
  simp only [Measure.restrict_univ, univ_inter] at h
  have hs := summable_of_sum_le (fun k => norm_nonneg (L (c0Coordinate 𝕜 k)))
    (c0_dual_finite_coefficient_bound L)
  unfold HasFiniteIntegral
  rw [h]
  have term (k : ℕ) : lebesgueVolume (J k) * ‖v k‖ₑ =
      ENNReal.ofReal ‖L (c0Coordinate 𝕜 k)‖ := by
    rw [← weighted L k, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_norm,
      ENNReal.ofReal_toReal (by rw [volume_J]; exact ENNReal.ofReal_ne_top)]
  simp_rw [term]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hs]
  exact ENNReal.ofReal_lt_top

theorem scalarWithoutPettis : Specs.JointAnalysis.AN03.D01_06.scalarWithoutPettis := by
  intro 𝕜 _ _ _
  have hm : StronglyMeasurable (exampleFunction 𝕜) := stronglyMeasurable_step _
  refine ⟨hm, ?_, ?_⟩
  · intro L
    exact (D11.Ch06.ScalarIntegral.native_integrable_iff _ _
      (L.continuous.comp_stronglyMeasurable hm).measurable).mpr (test_integrable L)
  rintro ⟨y,hy⟩
  have coord (j : ℕ) : y.val j = 1 := by
    let L : SequenceC0 𝕜 →L[𝕜] 𝕜 :=
      (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) ∞ j).comp (sequenceC0Submodule 𝕜).subtypeL
    change L y = _
    rw [hy L]
    have h := scalar_integral (values 𝕜) L MeasurableSet.univ (test_integrable L).integrableOn
    simp only [univ_inter, weighted] at h
    refine h.unique ?_
    refine (hasSum_ite_eq j (1 : 𝕜)).congr_fun fun k => ?_
    change (c0Coordinate 𝕜 k).val j = _
    simp only [c0Coordinate_apply, eq_comm (a := j)]
  have ht : Tendsto (fun j => y.val j) atTop (𝓝 0) := y.property
  simp_rw [coord] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end JointAnalysis.AN03.D01_06
