import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.FiniteBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C04_06

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04
open scoped ENNReal

universe u v

namespace JointAnalysis.AN03.FiniteBlocks

theorem finiteDisintegration :
    Specs.JointAnalysis.AN03.FiniteBlocks.finiteDisintegration.{u,v} := by
  intro S T mS mT hne hT M hM μ represents
  by_cases hz : M Set.univ = 0
  · have e : M = 0 := Measure.measure_univ_eq_zero.mp hz
    have eμ : μ = 0 := by simp [μ, e]
    constructor
    · refine ⟨Kernel.const S (Measure.dirac (Classical.choice hne)), inferInstance, ?_⟩
      intro C _
      simp [e, eμ]
    · intro K L _ _ _ _
      exact ⟨Set.univ, MeasurableSet.univ, by simp [eμ], by simp⟩
  let c := (M Set.univ)⁻¹
  let P := c • M
  have hf := measure_ne_top M Set.univ
  have hP : IsProbabilityMeasure P := by
    constructor
    rw [show P = c • M from rfl, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz hf
  have hm : P.map Prod.fst = c • μ :=
    Measure.map_smul c measurable_fst.aemeasurable
  have cancel : Function.Injective (fun x : ℝ≥0∞ => c * x) := by
    intro x y h
    have e := congrArg (fun z => M Set.univ * z) h
    simpa only [← mul_assoc, c, ENNReal.mul_inv_cancel hz hf, one_mul] using e
  obtain ⟨hbase, _, ⟨K, hK, eK⟩, unique⟩ := C04_06.disintegration hT P
  have bridge (L : Kernel S T) [IsMarkovKernel L] :
      represents L ↔ P = kernelMeasure (P.map Prod.fst) L := by
    constructor
    · intro h
      ext C hC
      rw [kernelMeasure_apply _ _ _ hC, hm, lintegral_smul_measure,
        show P = c • M from rfl, Measure.smul_apply, h C hC]
    · intro h C hC
      apply cancel
      have e := congrArg (fun Q : Measure (S × T) => Q C) h
      change P C = kernelMeasure (P.map Prod.fst) L C at e
      rw [kernelMeasure_apply _ _ _ hC, hm, lintegral_smul_measure,
        show P = c • M from rfl, Measure.smul_apply] at e
      exact e
  refine ⟨⟨K, hK, (bridge K).mpr eK⟩, ?_⟩
  intro L R hL hR eL eR
  obtain ⟨N, hN, hnull, eq⟩ := unique L R ((bridge L).mp eL) ((bridge R).mp eR)
  refine ⟨N, hN, cancel ?_, eq⟩
  rw [hm, Measure.smul_apply] at hnull
  change c * μ N = c * 0
  rw [mul_zero]
  exact hnull

end JointAnalysis.AN03.FiniteBlocks
