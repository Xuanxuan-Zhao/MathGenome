import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DoublingLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.LogIdeal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
namespace IndexGeometry.AN10.LogIdeal
open Filter Topology Finset

private def avg (a : BoundedSequence) (n : ℕ) : ℂ :=
  (n : ℝ)⁻¹ • ∑ k ∈ range n, a (2 ^ k)

private lemma avg_bound (a : BoundedSequence) (n : ℕ) : ‖avg a n‖ ≤ ‖a‖ := by
  by_cases hn : n = 0
  · simp [hn, avg]
  have hp : 0 < (n : ℝ) := by positivity
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    inv_mul_le_iff₀ hp]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (norm_sum_le_of_le (range n) (f := fun k => a (2 ^ k)) (n := fun _ => ‖a‖)
      (fun k _ => lp.norm_apply_le_norm ENNReal.top_ne_zero a _))

private def U : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma avg_limit (a : BoundedSequence) : ∃ z, Tendsto (avg a) U (𝓝 z) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖a‖).ultrafilter_le_nhds'
    (U.map (avg a)) (by
      change ∀ᶠ n in (U : Filter ℕ), avg a n ∈ Metric.closedBall 0 ‖a‖
      exact Eventually.of_forall fun n => by simpa [Metric.mem_closedBall] using avg_bound a n)
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z, hz⟩

private lemma avg_diff (a : BoundedSequence) :
    Tendsto (fun n => avg (double a) n - avg a n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (g := fun n : ℕ => (n : ℝ)⁻¹ * (‖a‖ + ‖a‖)) ?_ ?_
  · intro n
    have h := sum_range_sub (fun k => a (2 ^ k)) n
    simp only [pow_succ'] at h
    change ‖(n : ℝ)⁻¹ • (∑ k ∈ range n, a (2 * 2 ^ k)) -
      (n : ℝ)⁻¹ • (∑ k ∈ range n, a (2 ^ k))‖ ≤ _
    rw [← smul_sub, ← sum_sub_distrib, h, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (lp.norm_apply_le_norm ENNReal.top_ne_zero a _)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero a _))) (by positivity)
  · simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (‖a‖ + ‖a‖))

/-- Take all dyadic Cesàro limits along the same ultrafilter refining atTop. -/
theorem exists_doublingLimit :
    ∃ ω : BoundedSequence →ₗ[ℂ] ℂ, IsGeneralizedLimit ω := by
  choose L hL using avg_limit
  let ω : BoundedSequence →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := by
        intro a b
        apply tendsto_nhds_unique (hL (a + b))
        apply ((hL a).add (hL b)).congr'
        exact Eventually.of_forall fun n => by
          simp only [avg, lp.coeFn_add, Pi.add_apply, sum_add_distrib, smul_add]
      map_smul' := by
        intro c a
        change L (c • a) = c • L a
        apply tendsto_nhds_unique (hL (c • a))
        apply ((hL a).const_smul c).congr'
        exact Eventually.of_forall fun n => by
          simp only [avg, lp.coeFn_smul, Pi.smul_apply, ← Finset.smul_sum]
          exact smul_comm _ _ _ }
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨ω, ?_, ?_, ?_⟩
  · intro a ha
    change (L a).im = 0 ∧ 0 ≤ (L a).re
    constructor
    · apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hL a))
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => by
        simp [Function.comp, avg, Complex.smul_im, Complex.im_sum, fun i => (ha i).1]
    · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hL a))
      apply Eventually.of_forall
      intro n
      change 0 ≤ (avg a n).re
      rw [avg, Complex.smul_re, smul_eq_mul, Complex.re_sum]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => (ha _).2)
  · intro a z hz
    have hp : Tendsto (fun k : ℕ => (2 : ℕ+) ^ k) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2 : ℕ) by decide)).eventually
        (eventually_ge_atTop b.val)] with k hk
      rw [← PNat.coe_le_coe, PNat.pow_coe]
      exact hk
    exact tendsto_nhds_unique (hL a) ((hz.comp hp).cesaro_smul.mono_left hU)
  · intro a
    exact sub_eq_zero.mp (tendsto_nhds_unique ((hL (double a)).sub (hL a))
      ((avg_diff a).mono_left hU))

end IndexGeometry.AN10.LogIdeal
