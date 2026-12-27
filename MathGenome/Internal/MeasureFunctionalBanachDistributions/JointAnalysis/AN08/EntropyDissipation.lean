import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.EntropyDissipation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OUFlow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
open private coord2 from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.OUFlow
open private cd_one cd_cont from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianByParts
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private lemma boundedLimit {L : Filter ℝ} [L.IsCountablyGenerated]
    (F : ℝ → E n → ℝ) (f : E n → ℝ) (C : ℝ)
    (hc : ∀ t, Continuous (F t)) (hb : ∀ t x, ‖F t x‖ ≤ C)
    (hl : ∀ x, Tendsto (fun t => F t x) L (𝓝 (f x))) :
    Tendsto (fun t => ∫ x, F t x ∂stdGaussian (E n)) L (𝓝 (∫ x, f x ∂stdGaussian (E n))) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun t => (hc t).aestronglyMeasurable)
    (.of_forall fun t => .of_forall (hb t)) (integrable_const C) (.of_forall hl)

private lemma flowLimit {L : Filter ℝ} [L.IsCountablyGenerated] {a : ℝ}
    (ha : Tendsto (fun t : ℝ => Real.exp (-t)) L (𝓝 a))
    {h : E n → ℝ} (hh : Continuous h) {C : ℝ} (b : ∀ x, ‖h x‖ ≤ C) (x : E n) :
    Tendsto (fun t => ouFlow t h x) L
      (𝓝 (∫ g, h (a • x + Real.sqrt (1 - a^2) • g) ∂stdGaussian (E n))) := by
  refine boundedLimit (fun t g => h (Real.exp (-t) • x +
    Real.sqrt (1 - Real.exp (-t)^2) • g)) _ C (fun t => by fun_prop)
    (fun _ _ => b _) (fun g => ?_)
  exact (hh.tendsto _).comp ((ha.smul tendsto_const_nhds).add
    ((tendsto_const_nhds.sub (ha.pow 2)).sqrt.smul tendsto_const_nhds))

private def gen (H : E n → ℝ) (x : E n) :=
  (∑ i, coordD i (coordD i H) x) - ∑ i, x i * coordD i H x

private lemma genCont {H : E n → ℝ} (hc : ContDiff ℝ 2 H) : Continuous (gen H) := by
  apply Continuous.sub
  · exact continuous_finsetSum _ fun i _ => cd_cont (cd_one hc i) i
  · exact continuous_finsetSum _ fun i _ => Continuous.mul (by fun_prop)
      (cd_cont (hc.of_le (by norm_num)) i)

private lemma genBound {H : E n → ℝ} (hc : ContDiff ℝ 2 H)
    {C : ℝ} (d : ∀ x, ‖fderiv ℝ H x‖ ≤ C)
    (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ C) (x : E n) :
    ‖gen H x‖ ≤ n * C + n * (‖x‖ * C) := by
  unfold gen
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_)
    ((norm_sum_le _ _).trans ?_))
  · have hb (i : Fin n) : ‖coordD i (coordD i H) x‖ ≤ C := by
      rw [coord2 hc]
      let e : E n := EuclideanSpace.single i 1
      have he : ‖e‖ = 1 := by simp [e]
      let A := fderiv ℝ (fderiv ℝ H) x
      refine ((A e).le_opNorm e).trans ?_
      rw [he, mul_one]
      exact (A.le_opNorm e).trans (by rw [he, mul_one]; exact dd x)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  · have hb (i : Fin n) : ‖x i * coordD i H x‖ ≤ ‖x‖ * C := by
      rw [norm_mul]
      refine mul_le_mul (PiLp.norm_apply_le x i) ?_ (norm_nonneg _) (norm_nonneg _)
      exact ((fderiv ℝ H x).le_opNorm (EuclideanSpace.single i 1)).trans (by simpa using d x)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

private lemma entropyIBP {H : E n → ℝ} (hc : ContDiff ℝ 2 H)
    {l C : ℝ} (hl : 0 < l) (b : ∀ x, l ≤ H x)
    (d : ∀ x, ‖fderiv ℝ H x‖ ≤ C)
    (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ C) :
    (∫ x, (Real.log (H x) + 1) * gen H x ∂stdGaussian (E n)) =
      -(∫ x, (∑ i, coordD i H x ^ 2) / H x ∂stdGaussian (E n)) := by
  let v := fun x => Real.log (H x) + 1
  have hC := (norm_nonneg _).trans (d 0)
  have h1 := hc.of_le (show 1 ≤ 2 by norm_num)
  have hp (x) := hl.trans_le (b x)
  have hv : ContDiff ℝ 1 v := (h1.log fun x => (hp x).ne').add contDiff_const
  have dv (x) : fderiv ℝ v x = (H x)⁻¹ • fderiv ℝ H x :=
    ((((h1.differentiable one_ne_zero x).hasFDerivAt).log (hp x).ne').add_const 1).fderiv
  have bv (x) : ‖fderiv ℝ v x‖ ≤ l⁻¹ * C := by
    rw [dv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hp x)]
    exact mul_le_mul (by simpa only [one_div] using one_div_le_one_div_of_le hl (b x))
      (d x) (norm_nonneg _) (by positivity)
  have cond := expGrowth_generatorConditions v H hv hc
    (boundedDeriv_growth v _ hv (by positivity) bv).2
    (boundedDeriv_growth H C h1 hC d).2 (boundedSecondDeriv_growth H C hc hC dd)
  refine (gaussianGeneratorByParts v H hv hc cond).trans (congrArg Neg.neg ?_)
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold coordD
  rw [dv, smul_apply, smul_eq_mul]
  ring

private lemma scaledFlowBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E n → F} {C : ℝ} (b : ∀ x, ‖h x‖ ≤ C) (t r : ℝ) (hr : ‖r‖ ≤ 1) (x : E n) :
    ‖(r • ouFlow t h) x‖ ≤ C := by
  rw [Pi.smul_apply, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans ?_
  unfold ouFlow
  refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun g => b _)).trans ?_
  simp

theorem entropyDissipation : Specs.entropyDissipation := by
  intro n h hh l C hl bounds d dd
  let H := fun t => ouFlow t h
  let φ := fun y : ℝ => y * Real.log y
  let v := fun y : ℝ => Real.log y + 1
  have b (x) : ‖h x‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_pos (hl.trans_le (bounds x).1)]
    exact (bounds x).2
  have sp (t) := ouFlow_spatial t h hh C b d dd
  have hc (t) : ContDiff ℝ 2 (H t) := (sp t).1
  have hb (t x) : H t x ∈ Set.Icc l C := ouFlow_bounds t h hh.continuous l C bounds x
  have hp (t x) : 0 < H t x := hl.trans_le (hb t x).1
  have pc : Continuous φ := Real.continuous_mul_log
  have fc (t) : Continuous (fun x => φ (H t x)) := pc.comp (hc t).continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := l) (b := C)).exists_bound_of_continuousOn pc.continuousOn
  have fb (t x) : ‖φ (H t x)‖ ≤ B := hB _ (hb t x)
  refine ⟨?_, ?_, ?_⟩
  · have ha : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.comp continuous_neg).continuousWithinAt
        (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
    refine boundedLimit (fun t x => φ (H t x)) (fun x => φ (h x)) B fc fb (fun x => ?_)
    apply (pc.tendsto (h x)).comp
    simpa [H] using flowLimit ha hh.continuous b x
  · let m := ∫ x, h x ∂stdGaussian (E n)
    have lim (x : E n) : Tendsto (fun t => H t x) atTop (𝓝 m) := by
      simpa [H,m] using flowLimit Real.tendsto_exp_neg_atTop_nhds_zero hh.continuous b x
    have hm := boundedLimit (L := atTop) (fun t x => φ (H t x)) (fun _ => φ m)
      B fc fb (fun x => (pc.tendsto m).comp (lim x))
    rw [integral_const, probReal_univ, one_smul] at hm
    exact hm
  · intro t ht
    have ha (r : ℝ) (hr : 0 < r) : ‖Real.exp (-r)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr hr.le
    have D (r : ℝ) (hr : 0 < r) (x) : ‖fderiv ℝ (H r) x‖ ≤ C := by
      unfold H
      rw [(sp r).2.1]
      exact scaledFlowBound d r _ (ha r hr) x
    have DD (r : ℝ) (hr : 0 < r) (x) : ‖fderiv ℝ (fderiv ℝ (H r)) x‖ ≤ C := by
      unfold H
      rw [(sp r).2.2]
      exact scaledFlowBound dd r _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha r hr)) x
    have vc : ContinuousOn v (Set.Icc l C) :=
      (continuousOn_id.log (fun x hx => (hl.trans_le hx.1).ne')).add continuousOn_const
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn vc
    have hi : Integrable (fun x : E n => ‖x‖) (stdGaussian (E n)) :=
      (centeredGaussian_moments (stdGaussian_centered n)).2.1.norm
    have fi (r) : Integrable (fun x => φ (H r x)) (stdGaussian (E n)) :=
      Integrable.of_bound (fc r).aestronglyMeasurable B (.of_forall (fb r))
    have eq := entropyIBP (hc t) hl (fun x => (hb t x).1) (D t ht) (DD t ht)
    refine HasDerivAt.congr_deriv ?_ eq
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r x => φ (H r x)) (F' := fun r x => v (H r x) * gen (H r) x)
      (s := Set.Ioi 0) (lt_mem_nhds ht)
      (.of_forall fun r => (fi r).aestronglyMeasurable) (fi t)
      (Continuous.aestronglyMeasurable ?_) (.of_forall fun x r hr => ?_)
      (((integrable_const ((n : ℝ) * C)).add ((hi.mul_const C).const_mul (n : ℝ))).const_mul K)
      (.of_forall fun x r hr => ?_)).2
    · exact (vc.comp_continuous (hc t).continuous (hb t)).mul (genCont (hc t))
    · rw [norm_mul]
      exact mul_le_mul (hK _ (hb r x)) (genBound (hc r) (D r hr) (DD r hr) x)
        (norm_nonneg _) ((norm_nonneg _).trans (hK _ (hb r x)))
    · exact (Real.hasDerivAt_mul_log (hp r x).ne').comp r (ouFlow_time r hr h hh C b d dd x)

end JointAnalysis.AN08
