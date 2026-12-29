import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LpVariation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace JointExpansions.AN13

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}

private theorem scalarVariation (hp : 1 < p) (z w : 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖z - s • w‖ ^ p)
      (-p * RCLike.re (‖z - t • w‖ ^ (p - 2) • (conj (z - t • w) * w))) t := by
  let := InnerProductSpace.rclikeToReal 𝕜 𝕜
  have hd : HasDerivAt (fun s : ℝ => z - s • w) (-w) t := by
    simpa [RCLike.real_smul_eq_coe_mul] using! ((hasDerivAt_id' t).smul_const w).const_sub z
  have h := (hasFDerivAt_norm_rpow (z - t • w) hp).comp_hasDerivAt t hd
  convert! h using 1
  simp only [smul_apply, innerSL_apply_apply, inner_neg_right,
    smul_eq_mul, RCLike.smul_re]
  rw [← RCLike.inner_apply']
  rw [show inner ℝ (z - t • w) w = RCLike.re (inner 𝕜 (z - t • w) w) from rfl]
  ring

private theorem pairingBound (hp : 1 < p) (z w : 𝕜) {b : ℝ} (hb : ‖z‖ ≤ b) :
    ‖‖z‖ ^ (p - 2) • (conj z * w)‖ ≤ b ^ (p - 1) * ‖w‖ := by
  rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_of_nonneg (by positivity),
    ← mul_assoc, ← Real.rpow_add_one' (norm_nonneg _) (by linarith),
    show p - 2 + 1 = p - 1 by ring]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hb
    (sub_nonneg.mpr hp.le)) (norm_nonneg _)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r w : X → 𝕜}

private theorem majorant (hp : 1 < p) (hr : MemLp r (.ofReal p) μ)
    (hw : MemLp w (.ofReal p) μ) :
    Integrable (fun x => (‖r x‖ + ‖w x‖) ^ (p - 1) * ‖w x‖) μ := by
  have ht := sub_pos.mpr hp
  have h := (hr.norm.add hw.norm).norm_rpow_div (.ofReal (p - 1))
  rw [ENNReal.toReal_ofReal ht.le, ← ENNReal.ofReal_div_of_pos ht] at h
  have := ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl).symm.ennrealOfReal
  simpa only [Pi.mul_apply, Pi.add_apply, Real.norm_of_nonneg (add_nonneg
    (norm_nonneg _) (norm_nonneg _)), Pi.mul_def] using h.integrable_mul hw.norm

private theorem powerConvex (hp : 1 < p) (z w : 𝕜) (s t a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖z - (a * s + b * t) • w‖ ^ p ≤
      a * ‖z - s • w‖ ^ p + b * ‖z - t • w‖ ^ p := by
  have he : z - (a * s + b * t) • w = a • (z - s • w) + b • (z - t • w) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul,
      add_smul, mul_smul, mul_smul]
  refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith : 0 ≤ p))
    ((convexOn_rpow hp.le).2 (Set.mem_Ici.mpr (norm_nonneg (z - s • w)))
      (Set.mem_Ici.mpr (norm_nonneg (z - t • w))) ha hb hab)
  rw [he]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl)

theorem lpVariation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p)
    {r w : X → 𝕜} (hr : MemLp r (.ofReal p) μ) (hw : MemLp w (.ofReal p) μ) :
    Integrable (fun x => ‖r x‖ ^ (p - 2) • (conj (r x) * w x)) μ ∧
    ConvexOn ℝ Set.univ (fun t : ℝ => ∫ x, ‖r x - t • w x‖ ^ p ∂μ) ∧
    HasDerivAt (fun t : ℝ => ∫ x, ‖r x - t • w x‖ ^ p ∂μ)
      (-p * RCLike.re (∫ x, ‖r x‖ ^ (p - 2) • (conj (r x) * w x) ∂μ)) 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let F := fun (t : ℝ) (x : X) => ‖r x - t • w x‖ ^ p
  let G := fun (t : ℝ) (x : X) =>
    ‖r x - t • w x‖ ^ (p - 2) • (conj (r x - t • w x) * w x)
  let B := fun x => (‖r x‖ + ‖w x‖) ^ (p - 1) * ‖w x‖
  have hB : Integrable B μ := majorant hp hr hw
  have hF (t : ℝ) : Integrable (F t) μ := by
    have hi := (hr.sub (hw.const_smul t)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    exact hi
  have hpair : Integrable (fun x => ‖r x‖ ^ (p - 2) • (conj (r x) * w x)) μ := by
    refine hB.mono' ?_ (Eventually.of_forall fun x =>
      pairingBound hp _ _ (le_add_of_nonneg_right (norm_nonneg _)))
    have hm := hr.aestronglyMeasurable
    exact (hm.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.smul
      ((continuous_star.comp_aestronglyMeasurable hm).mul hw.aestronglyMeasurable)
  refine ⟨hpair, ⟨convex_univ, ?_⟩, ?_⟩
  · intro s _ t _ a b ha hb hab
    change (∫ x, F (a * s + b * t) x ∂μ) ≤
      a * (∫ x, F s x ∂μ) + b * (∫ x, F t x ∂μ)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hF s).const_mul a) ((hF t).const_mul b)]
    exact integral_mono (hF _) (((hF s).const_mul a).add ((hF t).const_mul b))
      fun x => powerConvex hp (r x) (w x) s t a b ha hb hab
  · let D := fun t x => -p * RCLike.re (G t x)
    have hG : Integrable (G 0) μ := by simpa [G] using hpair
    have hm : AEStronglyMeasurable (D 0) μ :=
      (aestronglyMeasurable_const).mul
        (RCLike.reCLM.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖D t x‖ ≤ p * B x := by
      refine Eventually.of_forall fun x t ht => ?_
      have ht' : ‖t‖ ≤ 1 := (show ‖t‖ < 1 by simpa [Metric.mem_ball] using ht).le
      have hle : ‖r x - t • w x‖ ≤ ‖r x‖ + ‖w x‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) ht'
      dsimp only [D]
      rw [norm_mul, norm_neg, Real.norm_of_nonneg hp0.le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((RCLike.abs_re_le_norm _).trans
        (pairingBound hp _ _ hle)) hp0.le
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun x => p * B x)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) (hF 0)
      hm hbound (hB.const_mul p)
      (Eventually.of_forall fun x t _ => scalarVariation hp (r x) (w x) t)).2
    dsimp only [D] at hd
    rw [integral_const_mul, integral_re hG] at hd
    simpa only [G, F, zero_smul, sub_zero] using hd

end JointExpansions.AN13
