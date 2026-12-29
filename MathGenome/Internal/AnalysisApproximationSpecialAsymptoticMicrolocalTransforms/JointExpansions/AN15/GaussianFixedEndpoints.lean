import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianFixedEndpoints
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianCrossing
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace AN15.Gaussian
open private weight_eq wi from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianCrossing
variable {L β : ℝ}

private lemma substitution (hl : 0 < L) (hb : 0 < β) :
    mass L β = weight L β / (L * β) * endpointFactor L β := by
  have h := (measurePreserving_add_right volume β).setIntegral_preimage_emb
    (MeasurableEquiv.addRight β).measurableEmbedding (weight L) (Ioi β)
  rw [show (fun x => x + β) ⁻¹' Ioi β = Ioi 0 by ext; simp] at h
  let g := fun v : ℝ => exp (-v - v^2 / (2 * L * β^2))
  have e : ∀ x, weight L (x + β) = weight L β * g (x * (L * β)) := by
    intro x
    unfold weight g
    rw [← exp_add]
    congr 1
    field_simp
    ring
  simp_rw [e] at h
  rw [mass, ← h, integral_const_mul, integral_comp_mul_right_Ioi g 0 (by positivity),
    zero_mul, smul_eq_mul]
  change _ = weight L β / (L * β) * ∫ v in Ioi (0 : ℝ), g v
  ring

private lemma factorBounds (hl : 0 < L) (hb : 0 < β) :
    endpointFactor L β ≤ 1 ∧
    |endpointFactor L β - 1| ≤ (∫ v in Ioi (0:ℝ), v^2 * exp (-v)) / (2 * L * β^2) := by
  let g := fun v : ℝ => exp (-v - v^2 / (2 * L * β^2))
  have ge : ∀ v, g v ≤ exp (-v) := fun v =>
    exp_le_exp.mpr (sub_le_self _ (by positivity))
  have hi := integrableOn_exp_neg_Ioi 0
  have hg : IntegrableOn g (Ioi 0) :=
    hi.mono' (by unfold g; fun_prop) (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact ge v)
  have hm : IntegrableOn (fun v : ℝ => v^2 * exp (-v)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 2) (p := 1) (by norm_num) (by norm_num)
  have hu : endpointFactor L β ≤ 1 :=
    (integral_mono hg hi ge).trans_eq integral_exp_neg_Ioi_zero
  refine ⟨hu, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu), neg_sub, ← integral_exp_neg_Ioi_zero,
    endpointFactor, ← integral_sub hi hg, ← integral_div]
  apply integral_mono (hi.sub hg) (hm.div_const _)
  intro v
  change exp (-v) - exp (-v - v^2 / (2 * L * β^2)) ≤ _
  rw [sub_eq_add_neg (-v), exp_add]
  dsimp only
  rw [mul_div_right_comm]
  nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(v^2 / (2 * L * β^2))))
    (exp_pos (-v)).le]

theorem positiveMass : PositiveMass := by
  intro β hb
  let M := ∫ v in Ioi (0:ℝ), v^2 * exp (-v)
  refine ⟨|M| / (2 * β^2), by positivity, fun L hL => ?_⟩
  have hl : 0 < L := by linarith
  refine ⟨substitution hl hb, (factorBounds hl hb).2.trans ?_⟩
  rw [div_div, show 2 * β^2 * L = 2 * L * β^2 by ring]
  exact div_le_div_of_nonneg_right (le_abs_self M) (by positivity)

private lemma massUpper (hl : 0 < L) (hb : 0 < β) :
    mass L β ≤ weight L β / (L * β) := by
  rw [substitution hl hb]
  have hw : 0 < weight L β := exp_pos _
  exact mul_le_of_le_one_right (by positivity) (factorBounds hl hb).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E}

private lemma firstOrder (h : Regular 2 f) (hL : 1 ≤ L) (b : ℝ) :
    ‖tail L b f - (mass L b • f 0 + (weight L b * L⁻¹) • divided f b)‖ ≤
      |supNorm (amplitude f 1)| * L⁻¹ * mass L b := by
  obtain ⟨_, he, hr⟩ := (expansion 1 le_rfl f h).2 L b hL
  simp only [Finset.sum_range_one, pow_zero, one_smul, zero_add, pow_one,
    smul_smul, show amplitude f 0 = f by rfl] at he hr
  rw [he, add_sub_cancel_left]
  have hm : 0 ≤ mass L b := integral_nonneg fun _ => (exp_pos _).le
  have hl : 0 < L := by linarith
  exact hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hm)

theorem positiveTail : PositiveTail := by
  intro E _ _ _ f h β hb
  obtain ⟨C,hC,hpos⟩ := positiveMass β hb
  let A := |supNorm (amplitude f 1)|
  have ha : 0 ≤ A := abs_nonneg _
  refine ⟨(A + C * ‖f 0‖) / β, by positivity, fun L hL => ?_⟩
  have hl : 0 < L := by linarith
  have hw : 0 < weight L β := exp_pos _
  let q := weight L β / (L * β)
  have hq : 0 ≤ q := by unfold q; positivity
  have e : q * β = weight L β * L⁻¹ := by unfold q; field_simp
  have hd := (division 0 f h).1 β
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (mass L β • f 0 +
    (weight L β * L⁻¹) • divided f β) _)
  refine (add_le_add ((firstOrder h hL β).trans
    (mul_le_mul_of_nonneg_left (massUpper hl hb) (by positivity)))
    (show ‖mass L β • f 0 + (weight L β * L⁻¹) • divided f β - q • f β‖ ≤
      q * (C / L) * ‖f 0‖ from ?_)).trans ?_
  · rw [hd, smul_add, smul_smul, e, add_sub_add_right_eq_sub, ← sub_smul,
      (hpos L hL).1, show weight L β / (L * β) * endpointFactor L β - q =
        q * (endpointFactor L β - 1) by unfold q; ring,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpos L hL).2 hq) (norm_nonneg _)
  · unfold q A
    exact le_of_eq (by ring)

private lemma weightUpper (hL : 1 ≤ L) (hb : β ≠ 0) :
    weight L β ≤ (2 / β^2) / √L := by
  have hl : 0 < L := by linarith
  rw [weight, neg_mul, neg_div, exp_neg, inv_eq_one_div]
  calc
    _ ≤ 1 / (L * β^2 / 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [add_one_le_exp (L * β^2 / 2)]
    _ = (2 / β^2) / L := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (sqrt_le_self_iff.mpr (Or.inr hL))

private lemma reflected (hl : 0 < L) (b : ℝ) :
    mass L (-b) + mass L b = √(2 * π) / √L := by
  have e := integral_comp_neg_Ioi (-b) (weight L)
  simp only [neg_neg, show ∀ t, weight L (-t) = weight L t by intro t; simp [weight]] at e
  rw [mass, mass, e, intervalIntegral.integral_Iic_add_Ioi (wi hl).integrableOn
    (wi hl).integrableOn, weight_eq, integral_gaussian,
    show π / (L / 2) = 2 * π / L by ring, sqrt_div (by positivity)]

private lemma omitted (hL : 1 ≤ L) (hb : β < 0) :
    mass L (-β) ≤ ((2 / β^2) / (-β)) / (L * √L) := by
  have hl : 0 < L := by linarith
  have hp := neg_pos.mpr hb
  refine (massUpper hl hp).trans ?_
  refine (div_le_div_of_nonneg_right (weightUpper hL hp.ne') (by positivity)).trans ?_
  rw [neg_sq]
  exact le_of_eq (by ring)

theorem negativeMass : NegativeMass := by
  intro β hb
  let D := (2 / β^2) / (-β)
  let S := √(2 * π)
  have hs : 0 < S := by unfold S; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun L : ℝ => D / S * L⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (D / S)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hl : 0 < L := by linarith
  have hm : 0 ≤ mass L (-β) := integral_nonneg fun _ => (exp_pos _).le
  rw [sqrt_div (by positivity)]
  change ‖mass L β / (S / √L) - 1‖ ≤ _
  have eq : mass L β / (S / √L) - 1 = -(mass L (-β) / (S / √L)) := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, ← add_div, add_comm,
      reflected hl, show √(2 * π) = S from rfl, div_self (by positivity)]
  rw [eq, norm_neg, Real.norm_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right (omitted hL hb) (by positivity)).trans ?_
  unfold D
  exact le_of_eq (by field_simp)

theorem negativeTail : NegativeTail := by
  intro E _ _ _ f h β hb
  let A := |supNorm (amplitude f 1)|
  let S := √(2 * π)
  let K := 2 / β^2
  let D := K / (-β)
  have ha : 0 ≤ A := abs_nonneg _
  have hs : 0 < S := by unfold S; positivity
  have hp := neg_pos.mpr hb
  have hk : 0 ≤ K := by unfold K; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨A * S + (D * ‖f 0‖ + K * ‖divided f β‖), by positivity, fun L hL => ?_⟩
  have hl : 0 < L := by linarith
  have hw : 0 < weight L β := exp_pos _
  have hm : 0 ≤ mass L (-β) := integral_nonneg fun _ => (exp_pos _).le
  have he : mass L (-β) + mass L β = S / √L := reflected hl β
  have hu : mass L β ≤ S / √L := by linarith
  rw [sqrt_div (by positivity)]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (mass L β • f 0 +
    (weight L β * L⁻¹) • divided f β) _)
  have aux : ‖mass L β • f 0 + (weight L β * L⁻¹) • divided f β - (S / √L) • f 0‖ ≤
      D / (L * √L) * ‖f 0‖ + K / √L * L⁻¹ * ‖divided f β‖ := by
    rw [← he, add_smul, add_comm (mass L (-β) • f 0), add_sub_add_left_eq_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm,
      Real.norm_of_nonneg (show 0 ≤ weight L β * L⁻¹ by positivity), add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right (omitted hL hb) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (weightUpper hL hb.ne) (by positivity)) (norm_nonneg _))
  refine (add_le_add ((firstOrder h hL β).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))) aux).trans ?_
  unfold A
  exact le_of_eq (by ring)

end AN15.Gaussian
