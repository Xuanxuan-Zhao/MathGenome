import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TraceWitness
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SeparateAP
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NullDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TensorTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_03

open scoped TensorProduct
namespace JointAnalysis.AN08.TraceWitness
open C06_01 C06_03 FiniteRankTensor TensorTrace

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- The trace obstruction for the canonical maps of C06-03 and TensorTrace. -/
theorem exists_trace_one (h : ¬ Specs.HasApproximationProperty 𝕜 X) :
    ∃ u : Projective 𝕜 (X →L[𝕜] 𝕜) X, projectiveJ 𝕜 X X u = 0 ∧ trace 𝕜 X u = 1 := by
  obtain ⟨w, L, hw, hfin⟩ := separateAP 𝕜 X h
  obtain ⟨f, _, hf, _, hL⟩ := nullDual 𝕜 X L
  let t := fun n : ℕ => inclusion true 𝕜 (X →L[𝕜] 𝕜) X (f n ⊗ₜ[𝕜] w.val n)
  have ht : Summable t := by
    apply Summable.of_norm_bounded (hf.mul_right ‖w.val‖)
    intro n
    exact (PiLinearize.embed_bound (f n) (w.val n)).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero w.val n)
        (norm_nonneg _))
  let u := ∑' n, t n
  refine ⟨u, ?_, ?_⟩
  · apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change (projectiveJ 𝕜 X X u).val x = 0
    obtain ⟨g, _, hg⟩ := exists_dual_vector'' 𝕜 ((projectiveJ 𝕜 X X u).val x)
    -- The rank-one operator z ↦ g(z)x is killed by the separator.
    have hr : J 𝕜 X X (g ⊗ₜ[𝕜] x) ∈ finiteRank 𝕜 X X := by
      rw [← range_J]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv, hv0⟩ := hfin _ hr
    have hs := g.hasSum ((ContinuousLinearMap.apply 𝕜 X x).hasSum
      ((approximable 𝕜 X X).subtypeL.hasSum ((projectiveJ 𝕜 X X).hasSum ht.hasSum)))
    have hz : g ((projectiveJ 𝕜 X X u).val x) = L v := by
      apply hs.unique
      apply (hL v).2.congr_fun
      intro n
      change g ((projectiveJ 𝕜 X X (t n)).val x) = f n (v.val n)
      dsimp only [t]
      rw [projectiveJ_inclusion, J_tmul, hv, J_tmul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hv0, hg] at hz
    exact norm_eq_zero.mp (by simpa using congrArg norm hz)
  · rw [← hw]
    apply ((trace 𝕜 X).hasSum ht.hasSum).unique
    apply (hL w).2.congr_fun
    intro n
    exact trace_tmul 𝕜 X (f n) (w.val n)

theorem witness : TraceWitnessSpec.witness := by
  intro K E _ _ _ _ h
  exact ⟨AN07.D03_02.tensorCore true K (E →L[K] K) E,
    AN07.D03_02.tensorTopology_eq true K (E →L[K] K) E,
    projectiveJ K E E, trace K E, projectiveJ_inclusion K E E, trace_tmul K E,
    exists_trace_one K E h⟩

end JointAnalysis.AN08.TraceWitness
