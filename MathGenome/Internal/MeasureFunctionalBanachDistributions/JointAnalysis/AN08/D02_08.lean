import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D02_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANONICAL
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_15
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_16
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

noncomputable section
open Filter Function TopologicalSpace ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
open scoped Topology
namespace JointAnalysis.AN08.D02_08
universe u

-- Geometric correction, following Mathlib's ContinuousLinearMap.exists_preimage_norm_le.
private lemma exactLift {𝕜 E Y : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (f : E →L[𝕜] Y)
    (step : ∀ y, ∃ x, ‖y - f x‖ ≤ 1 / 2 * ‖y‖ ∧ ‖x‖ ≤ ‖y‖)
    (y : Y) : ∃ x, f x = y ∧ ‖x‖ ≤ 2 * ‖y‖ := by
  choose g hg using step
  let h z := z - f (g z)
  have decay (n : ℕ) : ‖h^[n] y‖ ≤ (1 / 2) ^ n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hg _).1.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let a (n : ℕ) := g (h^[n] y)
  have bound (n : ℕ) : ‖a n‖ ≤ (1 / 2) ^ n * ‖y‖ := (hg _).2.trans (decay n)
  have s : Summable (fun n => ‖a n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) bound (summable_geometric_two.mul_right _)
  refine ⟨∑' n, a n, ?_, ?_⟩
  · have telescope (n : ℕ) : f (∑ i ∈ Finset.range n, a i) = y - h^[n] y := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, iterate_succ_apply']
        simp only [h, a, sub_sub_eq_add_sub, sub_add]
    have lim := (f.continuous.tendsto _).comp s.of_norm.hasSum.tendsto_sum_nat
    simp only [comp_def, telescope] at lim
    have hz : Tendsto (fun n : ℕ => h^[n] y) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) decay ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ‖y‖
    exact (tendsto_nhds_unique lim (tendsto_const_nhds.sub hz)).trans (sub_zero y)
  · refine (norm_tsum_le_tsum_norm s).trans ?_
    exact (s.tsum_le_tsum bound (summable_geometric_two.mul_right _)).trans
      (by rw [tsum_mul_right, tsum_geometric_two])

private abbrev L (𝕜 : Type) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 1

private lemma presentation (𝕜 Y : Type) [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] [SeparableSpace Y]
    [Nonempty (Metric.sphere (0 : Y) 1)] :
    ∃ f : L 𝕜 →L[𝕜] Y, ∀ y, ∃ x, f x = y ∧ ‖x‖ ≤ 2 * ‖y‖ := by
  let d := denseSeq (Metric.sphere (0 : Y) 1)
  let v (n : ℕ) : Y := d n
  have unit (n) : ‖v n‖ = 1 := by
    simp [v]
  let term (x : L 𝕜) (n : ℕ) := x n • v n
  have sn (x : L 𝕜) : Summable (fun n => ‖term x n‖) := by
    simpa [term, norm_smul, unit] using (lp.memℓp x).summable
  let T : L 𝕜 →ₗ[𝕜] Y :=
    { toFun := fun x => ∑' n, term x n
      map_add' := by
        intro x z
        rw [← (sn x).of_norm.tsum_add (sn z).of_norm]
        simp [term, add_smul]
      map_smul' := by
        intro c x
        simpa [term, mul_smul] using (sn x).of_norm.tsum_const_smul c }
  have b (x) : ‖T x‖ ≤ 1 * ‖x‖ := by
    refine (norm_tsum_le_tsum_norm (sn x)).trans ?_
    rw [lp.norm_eq_tsum_rpow (p := 1) (by simp) x]
    simp [term, norm_smul, unit]
  let f := T.mkContinuous 1 b
  refine ⟨f, exactLift f ?_⟩
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  let c : 𝕜 := ‖y‖
  have hc : c ≠ 0 := by simp [c, hy]
  let z : Metric.sphere (0 : Y) 1 := ⟨c⁻¹ • y, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm hy⟩
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq
    (Metric.sphere (0 : Y) 1)) z (1 / 2) (by norm_num)
  have err : ‖c⁻¹ • y - v n‖ ≤ 1 / 2 := by
    rw [← dist_eq_norm]
    exact hn.le
  let x : L 𝕜 := lp.single 1 n c
  have fx : f x = c • v n := by
    change ∑' i, term x i = _
    rw [tsum_eq_single n]
    · simp [term, x]
    · intro i hi
      simp [term, x, Pi.single_eq_of_ne hi]
  refine ⟨x, ?_, by simp [x, lp.norm_single zero_lt_one, c]⟩
  rw [fx, ← smul_inv_smul₀ hc y, ← smul_sub, norm_smul, smul_inv_smul₀ hc y]
  rw [mul_comm (1 / 2 : ℝ)]
  simpa [c] using mul_le_mul_of_nonneg_left err (norm_nonneg c)

private theorem bad (𝕜 : Type) [RCLike 𝕜] :
    Specs.JointAnalysis.AN08.D02_08.badQuotient.{u} 𝕜 := by
  let : CompleteSpace (SequenceC0 𝕜) :=
    (C01ExamplesComplete.sequence_c0_closed 𝕜).isComplete.completeSpace_coe
  have hb := Canonical.c0Basis 𝕜
  let : SeparableSpace (SequenceC0 𝕜) :=
    C15Canonical.schauder_basis_separable 𝕜 _ _ hb.1.1
  let : Nonempty (Metric.sphere (0 : SequenceC0 𝕜) 1) :=
    ⟨⟨C15Canonical.Spec.c0Unit 𝕜 0, by
      rw [Metric.mem_sphere, dist_zero_right]
      exact hb.2.1 0⟩⟩
  obtain ⟨f, hf⟩ := presentation 𝕜 (SequenceC0 𝕜)
  have surj : Surjective f := fun y => (hf y).imp fun _ h => h.1
  let : IsClosed (f.ker : Set (L 𝕜)) := f.isClosed_ker
  let g := f.ker.liftQL f le_rfl
  have bij : Bijective g := (f.toLinearMap.quotKerEquivOfSurjective surj).bijective
  let e : (L 𝕜 ⧸ f.ker) ≃L[𝕜] SequenceC0 𝕜 :=
    ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr bij.1)
      (LinearMap.range_eq_top.mpr bij.2)
  refine ⟨f.ker, f.isClosed_ker, ?_⟩
  intro h
  have hr := (AN03.C03_15.rnp_iso.{u} e).mp h
  rw [NormedSpace.restrictScalars_eq] at hr
  exact D02_07.noRNP.{0,u} 𝕜 hr

theorem quotientFailure : Specs.JointAnalysis.AN08.D02_08.quotientFailure.{u} :=
  ⟨⟨AN03.C03_16.sequence_l1.{u}.1.1, bad ℝ⟩,
   ⟨AN03.C03_16.sequence_l1.{u}.2.1, bad ℂ⟩⟩

end JointAnalysis.AN08.D02_08
