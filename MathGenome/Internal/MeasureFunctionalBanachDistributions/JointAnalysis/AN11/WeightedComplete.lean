import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedComplete
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.Peetre Specs.JointAnalysis.AN11.WeightedComplete
namespace JointAnalysis.AN11.WeightedComplete
variable {d : ℕ} {p q : ℝ≥0∞} {w : Euclidean d → ℝ} {s : ℝ} {F : Bool}

lemma power_bounds (hp : 0 < p) (hq : 0 < q) :
    0 < power p q ∧ power p q ≤ 1 ∧ ENNReal.ofReal (power p q) ≤ p ∧
    ENNReal.ofReal (power p q) ≤ q := by
  have h : min 1 (min p q) < ∞ := lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top
  unfold power
  rw [ENNReal.ofReal_toReal h.ne]
  exact ⟨ENNReal.toReal_pos (lt_min zero_lt_one (lt_min hp hq)).ne' h.ne,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left 1 (min p q)),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
  [TopologicalSpace E] [ContinuousENorm E] {r : ℝ}

private lemma raised (hr : 0 < r) {g : X → E} (hg : AEStronglyMeasurable g μ) :
    eLpNorm g p μ ^ r = eLpNorm (fun x => ‖g x‖ₑ ^ r) (p / ENNReal.ofReal r) μ := by
  rw [eLpNorm_enorm_rpow g hg hr, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top]

private lemma power_le (hr : 0 < r) (hp : ENNReal.ofReal r ≤ p)
    {f g h : X → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hh : AEStronglyMeasurable h μ)
    (H : ∀ x, ‖h x‖ₑ ^ r ≤ ‖f x‖ₑ ^ r + ‖g x‖ₑ ^ r) :
    eLpNorm h p μ ^ r ≤ eLpNorm f p μ ^ r + eLpNorm g p μ ^ r := by
  rw [raised hr hf, raised hr hg, raised hr hh]
  have h1 : 1 ≤ p / ENNReal.ofReal r :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa)
  refine le_trans (eLpNorm_mono_enorm (by fun_prop) ?_) (eLpNorm_add_le h1)
  intro x
  simpa using H x

private lemma discrete (g : ℕ → ℝ≥0∞) : AEStronglyMeasurable g Measure.count :=
  (measurable_of_countable g).aestronglyMeasurable

private lemma rows {g : ℕ → X → ℝ≥0∞} (hq : 0 < q)
    (hg : ∀ j, AEMeasurable (g j) μ) :
    AEStronglyMeasurable (fun x => eLpNorm (fun j => g j x) q Measure.count) μ := by
  apply AEMeasurable.aestronglyMeasurable
  by_cases ht : q = ∞
  · subst q
    simp_rw [eLpNorm_exponent_top (discrete _), eLpNormEssSup_eq_iSup
      (μ := (Measure.count : Measure ℕ)) (by intro; simp)]
    exact AEMeasurable.iSup hg
  simp_rw [eLpNorm_eq_eLpNorm' hq.ne' ht (discrete _), eLpNorm'_eq_lintegral_enorm,
    lintegral_count]
  exact (AEMeasurable.tsum (fun i => (hg i).pow_const q.toReal)).pow_const _

theorem triangle : triangleType := by
  intro d w s p q hp hq F g h hg hh
  obtain ⟨hr,hr1,hrp,hrq⟩ := power_bounds hp hq
  have H (j x) : ‖(g+h) j x‖ₑ ^ power p q ≤ ‖g j x‖ₑ ^ power p q + ‖h j x‖ₑ ^ power p q :=
    (ENNReal.rpow_le_rpow (enorm_add_le _ _) hr.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hr.le hr1)
  have scale (j : ℕ) (a b c : ℝ≥0∞) (hab : a ^ power p q ≤ b ^ power p q + c ^ power p q) :
      (factor s j * a) ^ power p q ≤ (factor s j * b) ^ power p q + (factor s j * c) ^ power p q := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← mul_add]
    exact mul_le_mul_right hab _
  cases F
  · apply power_le hr hrq (discrete _) (discrete _) (discrete _)
    intro j
    exact scale j _ _ _ (power_le hr hrp (hg j) (hh j) ((hg j).add (hh j)) (H j))
  · have R (f : Family d) (hf : Meas (spatial w p) f) :=
      rows (g := fun j x => factor s j * ‖f j x‖ₑ) hq
        (fun j => aemeasurable_const.mul (hf j).enorm)
    apply power_le hr hrp (R g hg) (R h hh) (R (g+h) (fun j => (hg j).add (hh j)))
    intro x
    apply power_le hr hrq (discrete _) (discrete _) (discrete _)
    exact fun j => scale j _ _ _ (H j x)

private lemma fatou {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞}
    (hp : 0 < p) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ x ∂μ, g x ≤ liminf (fun n => f n x) atTop) :
    eLpNorm g p μ ≤ liminf (fun n => eLpNorm (f n) p μ) atTop := by
  by_cases ht : p = ∞
  · subst p
    simp_rw [eLpNorm_exponent_top hg, eLpNorm_exponent_top (hf _), eLpNormEssSup]
    exact (essSup_mono_ae h).trans (ENNReal.essSup_liminf_le _)
  have h0 := ENNReal.toReal_pos hp.ne' ht
  have iso (u : ℕ → ℝ≥0∞) : (liminf u atTop) ^ p.toReal =
      liminf (fun n => u n ^ p.toReal) atTop := by
    refine ((ENNReal.strictMono_rpow_of_pos h0).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective h0.ne').2).liminf_apply ?_ ?_ ?_ ?_
    all_goals isBoundedDefault
  apply (ENNReal.strictMono_rpow_of_pos h0).le_iff_le.mp
  rw [iso]
  simp_rw [eLpNorm_eq_eLpNorm' hp.ne' ht hg, eLpNorm_eq_eLpNorm' hp.ne' ht (hf _),
    eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h0.ne',
    ENNReal.rpow_one]
  refine le_trans ?_ (lintegral_liminf_le' fun n => (hf n).enorm.pow_const p.toReal)
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  exact (ENNReal.rpow_le_rpow hx h0.le).trans_eq (iso _)

private lemma row_meas (hq : 0 < q) {g : Family d} (hg : Meas (spatial w p) g) (s : ℝ) :
    AEStronglyMeasurable (fun x => eLpNorm (fun j => factor s j * ‖g j x‖ₑ) q Measure.count) (spatial w p) :=
  rows (g := fun j x => factor s j * ‖g j x‖ₑ) hq (fun j => aemeasurable_const.mul (hg j).enorm)

lemma mixed_fatou (hp : 0 < p) (hq : 0 < q) {f : ℕ → Family d} {g : Family d}
    (hf : ∀ n, Meas (spatial w p) (f n)) (hg : Meas (spatial w p) g)
    (h : ∀ᵐ x ∂spatial w p, ∀ j, Tendsto (fun n => f n j x) atTop (𝓝 (g j x))) :
    mixed w s p q F g ≤ liminf (fun n => mixed w s p q F (f n)) atTop := by
  cases F
  · apply fatou hq (fun _ => discrete _) (discrete _)
    filter_upwards with j
    have hj := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := p) (fun n => hf n j) (g j) (hg j)
      (h.mono fun x hx => hx j)
    have hm := ENNReal.le_liminf_mul (f := atTop) (u := fun _ : ℕ => factor s j)
      (v := fun n => eLpNorm (f n j) p (spatial w p))
    rw [liminf_const] at hm
    exact (mul_le_mul_right hj _).trans hm
  · apply fatou hp (fun n => row_meas hq (hf n) s) (row_meas hq hg s)
    filter_upwards [h] with x hx
    apply fatou hq (fun _ => discrete _) (discrete _)
    filter_upwards with j
    exact le_of_eq ((ENNReal.Tendsto.const_mul (hx j).enorm (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm)

lemma component (hp : 0 < p) (hq : 0 < q) {g : Family d}
    (hg : Meas (spatial w p) g) (j : ℕ) :
    eLpNorm (g j) p (spatial w p) ≤ (factor s j)⁻¹ * mixed w s p q F g := by
  have hj : 0 < factor s j := ENNReal.ofReal_pos.mpr (by positivity)
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hj.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  cases F
  · exact enorm_le_eLpNorm_count
      (fun i => factor s i * eLpNorm (g i) p (spatial w p)) j hq.ne'
  · rw [← eLpNorm_enorm _ (hg j), ← eLpNorm_const_mul_ennreal_of_pos hp]
    apply eLpNorm_mono_enorm (aemeasurable_const.mul (hg j).enorm |>.aestronglyMeasurable)
    intro x
    exact enorm_le_eLpNorm_count (fun i => factor s i * ‖g i x‖ₑ) j hq.ne'

private lemma ae_series (hr : 0 < r) (hr1 : r ≤ 1) (hp : ENNReal.ofReal r ≤ p)
    {f : ℕ → X → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∑' n, (eLpNorm (f n) p μ) ^ r < ∞) :
    ∀ᵐ x ∂μ, Summable (fun n => ‖f n x‖) := by
  have h1 : 1 ≤ p / ENNReal.ofReal r :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hr).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa)
  have H : ∑' n, eLpNorm (fun x => ‖f n x‖ ^ r) (p / ENNReal.ofReal r) μ ≠ ∞ := by
    simp_rw [eLpNorm_norm_rpow _ (hf _) hr, ENNReal.div_mul_cancel
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    exact h.ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top h1 H] with x hx
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hx
  apply hx.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hx.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hl : ‖f n x‖ ≤ 1 := by
    by_contra! h'
    exact (not_lt_of_ge (Real.one_le_rpow h'.le hr.le)) hn
  simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (f n x)) hl hr.le hr1

private lemma fast {A : Type} [Sub A] {N : A → ℝ≥0∞} {f : ℕ → A}
    (hc : CauchyFor N f) (hr : 0 < r) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      ∑' n, N (f (u n) - f (u (n+1))) ^ r < ∞ := by
  let b := (2 : ℝ≥0∞)⁻¹
  have hb : 0 < b := by unfold b; norm_num
  have hb1 : b < 1 := by unfold b; norm_num
  choose k hk using fun n : ℕ => hc ((b ^ n) ^ r⁻¹) (by positivity)
  let u := fun n => max n (max (k (n-1)) (k n))
  refine ⟨u,tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_id, ?_⟩
  have h (n) : N (f (u n) - f (u (n+1))) ^ r ≤ b ^ n := by
    have H := hk n (u n) (le_max_of_le_right (le_max_right _ _)) (u (n+1))
      (le_max_of_le_right (le_max_left _ _))
    simpa [← ENNReal.rpow_mul, hr.ne'] using ENNReal.rpow_le_rpow H hr.le
  refine (ENNReal.tsum_le_tsum h).trans_lt ?_
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hb1)

private lemma limit_of_subsequence (hp : 0 < p) (hq : 0 < q)
    {g : ℕ → Family d} (hg : ∀ n, Meas (spatial w p) (g n))
    (hfin : ∀ n, mixed w s p q F (g n) < ∞) (hc : CauchyFor (mixed w s p q F) g)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {h : Family d}
    (H : ∀ᵐ x ∂spatial w p, ∀ j, Tendsto (fun n => g (u n) j x) atTop (𝓝 (h j x))) :
    Meas (spatial w p) h ∧ mixed w s p q F h < ∞ ∧
    Tendsto (fun n => mixed w s p q F (g n - h)) atTop (𝓝 0) := by
  have hm : Meas (spatial w p) h := fun j =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => hg (u n) j) (H.mono fun x hx => hx j)
  have B (ε) (he : 0 < ε) := hc ε he
  refine ⟨hm,?_,ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_⟩
  · obtain ⟨k,hk⟩ := B 1 zero_lt_one
    obtain ⟨hr,_⟩ := power_bounds hp hq
    apply (ENNReal.rpow_lt_top_iff_of_pos hr).mp
    have h1 := mixed_fatou (s := s) (F := F) hp hq (fun n => hg (u n)) hm H
    refine (ENNReal.rpow_le_rpow h1 hr.le).trans_lt ?_
    have h2 : (liminf (fun n => mixed w s p q F (g (u n))) atTop) ^ power p q =
        liminf (fun n => mixed w s p q F (g (u n)) ^ power p q) atTop := by
      refine ((ENNReal.strictMono_rpow_of_pos hr).orderIsoOfSurjective _
        (ENNReal.rpow_left_bijective hr.ne').2).liminf_apply ?_ ?_ ?_ ?_
      all_goals isBoundedDefault
    rw [h2]
    refine lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) ?_)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, (ENNReal.rpow_lt_top_iff_of_pos hr).mpr (hfin k)⟩)
    intro b hb
    obtain ⟨n,hn,hn'⟩ := (hb.and (hu.eventually (eventually_ge_atTop k))).exists
    have T := triangle w s hp hq F (g (u n) - g k) (g k)
      (fun j => (hg _ j).sub (hg _ j)) (hg k)
    rw [sub_add_cancel] at T
    exact hn.trans (T.trans (add_le_add_left (by
      simpa using ENNReal.rpow_le_rpow (hk _ hn' k le_rfl) hr.le) _))
  · obtain ⟨k,hk⟩ := B ε he
    filter_upwards [eventually_ge_atTop k] with n hn
    refine (mixed_fatou hp hq (f := fun m => g n - g (u m))
      (fun m j => (hg n j).sub (hg _ j)) (fun j => (hg n j).sub (hm j))
      (H.mono fun x hx j => tendsto_const_nhds.sub (hx j))).trans ?_
    apply liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨m,hm',hm''⟩ := (hb.and (hu.eventually (eventually_ge_atTop k))).exists
    exact hm'.trans (hk _ hn _ hm'')

theorem arrays : arraysType := by
  intro d w s p q hp hq F N g hg hfin hc
  obtain ⟨hr,hr1,hrp,_⟩ := power_bounds hp hq
  obtain ⟨u,hu,hU⟩ := fast hc hr
  let f := fun n => g (u n) - g (u (n+1))
  have hf (n) : Meas (spatial w p) (f n) := fun j => (hg _ j).sub (hg _ j)
  have H (j : ℕ) : ∀ᵐ x ∂spatial w p, Summable (fun n => ‖f n j x‖) := by
    apply ae_series hr hr1 hrp (fun n => hf n j)
    have hj : 0 < factor s j := ENNReal.ofReal_pos.mpr (by positivity)
    refine (ENNReal.tsum_le_tsum (fun n => ENNReal.rpow_le_rpow
      (component (F := F) (s := s) hp hq (hf n) j) hr.le)).trans_lt ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr.le (ENNReal.inv_ne_top.mpr hj.ne')) hU
  refine ⟨fun j x => limUnder atTop (fun n => g (u n) j x),
    limit_of_subsequence hp hq hg hfin hc hu ?_⟩
  filter_upwards [ae_all_iff.mpr H] with x hx j
  apply CauchySeq.tendsto_limUnder
  apply cauchySeq_of_summable_dist
  simp only [dist_eq_norm]
  exact hx j
open AN06.Fourier hiding Euclidean
open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries

variable {a : Axis d} {φ : ℕ → Symbol d}

private lemma support_of (φ : ℕ → Symbol d) (j : ℕ) (u : WeakTempered d)
    {S : Set (Euclidean d)} (h : ∀ x, (φ j).val x ≠ 0 → x ∈ S) :
    Supported (block φ j u) S := by
  intro η hη
  rw [block, Tempered.multiplier_apply, ContinuousLinearEquiv.apply_symm_apply,
    Tempered.multiply_apply]
  have he : SchwartzMap.smulLeftCLM ℂ (φ j).val η = 0 := by
    ext x
    have ht : (φ j).val.HasTemperateGrowth := ((φ j).property.2.toSchwartzMap (φ j).property.1).hasTemperateGrowth
    rw [Tempered.schwartzMultiply_apply ht]
    by_cases hx : (φ j).val x = 0
    · simp [hx]
    · simp [(hη x (h x hx)).self_of_nhds]
  rw [he,map_zero]

private lemma reproducer (hφ : Admissible a φ) :
    ∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ j : ℕ, ∀ u : WeakTempered d, ∀ η : Test d,
        block φ (j+1) u η = block φ (j+1) u (transposeFilter (rescale a (j+1) m) η) := by
  obtain ⟨n,hn,he⟩ := profile hφ
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨B,hB⟩ := n.property.2.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let f : ContDiffBump (0 : Euclidean d) := ⟨δ/2,δ,by positivity,by linarith⟩
  let g : ContDiffBump (0 : Euclidean d) := ⟨|B|+1,|B|+2,by positivity,by linarith⟩
  let m : Symbol d := ⟨fun x => (g x : ℂ) * (1 - (f x : ℂ)),
    (Complex.ofRealCLM.contDiff.comp g.contDiff).mul
      (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp f.contDiff)),
    (g.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right⟩
  refine ⟨m, ?_, ?_⟩
  · filter_upwards [f.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self f.rIn_pos)] with x hx
    change f x = 1 at hx
    simp [m,hx]
  have hm (x) (hx : n.val x ≠ 0) : m.val x = 1 := by
    have h1 : δ ≤ dist x 0 := le_of_not_gt (fun h => hx (H h))
    have h2 : ‖x‖ ≤ B := hB x (subset_closure (show x ∈ Function.support n.val from hx))
    have h3 : x ∈ Metric.ball 0 g.rIn := mem_ball_zero_iff.mpr
      (lt_of_le_of_lt (h2.trans (le_abs_self _)) (lt_add_one _))
    have h4 : g x = 1 := (g.eventuallyEq_one_of_mem_ball h3).self_of_nhds
    simp [m,f.zero_of_le_dist h1,h4]
  intro j u η
  let k := rescale a (j+1) m
  suffices hh : Tempered.multiplier k.val (block φ (j+1) u) = block φ (j+1) u from
    congrArg (fun v : WeakTempered d => v η) hh.symm
  rw [Tempered.multiplier_apply, ContinuousLinearEquiv.symm_apply_eq, block,
    Tempered.multiplier_apply, ContinuousLinearEquiv.apply_symm_apply]
  ext ψ
  rw [Tempered.multiply_apply,Tempered.multiply_apply,Tempered.multiply_apply]
  congr 1
  ext x
  have ht (l : Symbol d) : l.val.HasTemperateGrowth := (l.property.2.toSchwartzMap l.property.1).hasTemperateGrowth
  simp only [Tempered.schwartzMultiply_apply (ht _)]
  rw [he]
  by_cases hx : (rescale a (j+1) n).val x = 0
  · rw [hx,zero_mul,zero_mul]
  · rw [show k.val x = 1 from hm _ hx, one_mul]

variable [NeZero d]
private lemma rho_bound (ha : Valid a) (x : Euclidean d) : rho a x ≤ 1 + ‖x‖^2 := by
  apply ciSup_le
  intro i
  have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have h : |x i| ^ (1 / a i) ≤ max 1 ‖x‖ :=
    (Real.rpow_le_rpow (abs_nonneg _) (hi.trans (le_max_right _ _))
      (div_nonneg zero_le_one (zero_le_one.trans (ha i)))).trans
        (Real.rpow_le_self_of_one_le (le_max_left _ _) (div_le_self zero_le_one (ha i)))
  exact h.trans (max_le (by simp) (by nlinarith [sq_nonneg (‖x‖-1)]))

private lemma scaled_support (ha : Valid a) (hφ : Admissible a φ) :
    ∃ C : ℝ, ∀ j u, Supported (block φ j u) {ξ | rho a ξ ≤ C * 2^j} := by
  obtain ⟨m,_,he⟩ := profile hφ
  have bound (n : Symbol d) : ∃ R : ℝ, ∀ x, n.val x ≠ 0 → rho a x ≤ R := by
    obtain ⟨B,hB⟩ := n.property.2.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨1+B^2,fun x hx => (rho_bound ha x).trans ?_⟩
    have h : ‖x‖ ≤ B := hB x (subset_closure (show x ∈ Function.support n.val from hx))
    gcongr
  obtain ⟨R,hR⟩ := bound (φ 0)
  obtain ⟨T,hT⟩ := bound m
  refine ⟨max R T,fun j u => support_of φ j u ?_⟩
  intro x hx
  change rho a x ≤ _
  cases j with
  | zero => simpa using (hR x hx).trans (le_max_left R T)
  | succ j =>
    rw [he] at hx
    have h := (hT (dilation a ((2:ℝ)^(j+1))⁻¹ x) hx).trans (le_max_right R T)
    rw [Diagonal.homogeneous ha (by positivity), inv_mul_le_iff₀ (by positivity), mul_comm] at h
    exact h

omit [NeZero d] in
lemma blocks_meas (φ : ℕ → Symbol d) (u : WeakTempered d) (μ : Measure (Euclidean d)) :
    Meas μ (blockFun φ u) :=
  fun j => (ScaledKernels.action φ u j).1.choose.1.continuous.aestronglyMeasurable

private lemma pointwise (ha : Valid a) (hφ : Admissible a φ) (hw : Allowed a w)
    (s : ℝ) (hp : 0 < p) (hq : 0 < q) (F : Bool) :
    let N := fun u => mixed w s p q F (blockFun φ u)
    ∃ b t D : ℝ, 0 ≤ t ∧ 0 ≤ D ∧ ∀ u, N u < ∞ → ∀ j x,
      ‖blockFun φ u j x‖ ≤ ((2:ℝ)^j)^b * (1 + ‖x‖^2)^t * D * (N u).toReal := by
  intro N
  have hc (u) (hu : N u < ∞) (j) :
      MemLp (blockFun φ u j) p (spatial w p) ∧
      (eLpNorm (blockFun φ u j) p (spatial w p)).toReal ≤ ((2:ℝ)^j)^(-s) * (N u).toReal := by
    have h := component (s := s) (F := F) hp hq (blocks_meas φ u (spatial w p)) j
    have hj : 0 < factor s j := ENNReal.ofReal_pos.mpr (by positivity)
    have ht := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hj) hu
    refine ⟨h.trans_lt ht, (ENNReal.toReal_mono ht.ne h).trans_eq ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, factor, ENNReal.toReal_ofReal (by positivity),
      Real.rpow_neg (by positivity),Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  by_cases ht : p = ∞
  · subst p
    refine ⟨-s,0,1,le_rfl,zero_le_one,fun u hu j x => ?_⟩
    obtain ⟨hmem,h⟩ := hc u hu j
    simp only [spatial, ite_true] at hmem h
    have htop : eLpNorm (blockFun φ u j) ∞ volume < ∞ := hmem
    rw [eLpNorm_exponent_top (blocks_meas φ u volume j)] at htop h
    have H : ∀ᵐ z, ‖blockFun φ u j z‖ ≤ ((2:ℝ)^j)^(-s) * (N u).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := blockFun φ u j)] with z hz
      simpa using (ENNReal.toReal_mono htop.ne hz).trans h
    have hclosed := isClosed_le (ScaledKernels.action φ u j).1.choose.1.continuous.norm
      (continuous_const (y := ((2:ℝ)^j)^(-s) * (N u).toReal))
    simpa using (closure_minimal (Set.Subset.refl _) hclosed (Measure.dense_of_ae H x))
  obtain ⟨C,hC⟩ := scaled_support ha hφ
  obtain ⟨l,hl⟩ := Diagonal.membership hw
  have hp' := ENNReal.toReal_pos hp.ne' ht
  have hl' : 1 < l := hl.1
  obtain ⟨r,hr,hrr⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num)
    (div_pos hp' (zero_lt_one.trans hl')))
  obtain ⟨hr1,hrl⟩ := lt_min_iff.mp hrr
  have hrp := hrl.trans_le (div_le_self hp'.le hl'.le)
  have hw' : Ah a (p.toReal / r) w := Diagonal.persistent hl ((le_div_iff₀ hr).mpr (by
    rw [mul_comm]; exact ((lt_div_iff₀ (zero_lt_one.trans hl')).mp hrl).le))
  let t := Q a / r
  have ht0 : 0 ≤ t := div_nonneg (Finset.sum_nonneg fun i _ => zero_le_one.trans (ha i)) hr.le
  obtain ⟨_,D,_,hD,h⟩ := Peetre.growth ha hr hr1 hrp hw' C (t+1) (lt_add_one _)
  rw [ENNReal.ofReal_toReal ht] at h
  refine ⟨t + -s,t,D.toReal * 3^t,ht0,by positivity,fun u hu j x => ?_⟩
  obtain ⟨hmem,hj⟩ := hc u hu j
  simp only [spatial,ite_eq_right ht] at hmem hj
  have hx := (h j _ (hC j u) _ (ScaledKernels.action φ u j).1 hmem x).2.2
  have hn : 0 ≤ rho a x := (Real.rpow_nonneg (abs_nonneg _) _).trans
    (le_ciSup (Set.finite_range (fun i => |x i| ^ (1/a i))).bddAbove (0 : Fin d))
  have H := ENNReal.toReal_mono (ENNReal.mul_lt_top (ENNReal.mul_lt_top hD
    ENNReal.ofReal_lt_top) hmem).ne hx
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at H
  have hs := Real.rpow_le_rpow (by positivity : 0 ≤ 2 + rho a x)
    (show 2 + rho a x ≤ 3 * (1 + ‖x‖^2) by nlinarith [rho_bound ha x]) ht0
  refine H.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ ((2:ℝ)^j)^t)) D.toReal_nonneg) hj (by positivity) (by positivity)).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),Real.rpow_add (by positivity)]
  exact le_of_eq (by ac_rfl)

omit [NeZero d] in
private lemma pairing (b t D : ℝ) (hD : 0 ≤ D) :
    ∃ P : Seminorm ℂ (Test d), Continuous P ∧
    ∀ (j : ℕ) (u : WeakTempered d) (A : ℝ), 0 ≤ A →
      (∀ x, ‖blockFun φ u j x‖ ≤ ((2:ℝ)^j)^b * (1 + ‖x‖^2)^t * D * A) →
      ∀ η : Test d, ‖block φ j u η‖ ≤ ((2:ℝ)^j)^b * P η * A := by
  let W := fun x : Euclidean d => ((1 + ‖x‖^2)^t : ℝ)
  have hw : (Complex.ofReal ∘ W).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ t)
  let T := SchwartzMap.smulLeftCLM ℂ (Complex.ofReal ∘ W)
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Euclidean d))).comp T
  refine ⟨D.toNNReal • (normSeminorm ℂ _).comp L.toLinearMap,
    continuous_const.mul L.continuous.norm,fun j u A hA hu η => ?_⟩
  obtain ⟨hr,he⟩ := (ScaledKernels.action φ u j).1
  rw [← he, Tempered.regularFunction_apply]
  change _ ≤ _ * (D.toNNReal.val * ‖(T η).toLp 1 volume‖) * A
  have heq : ‖(T η).toLp 1 volume‖ = ∫ x, ‖T η x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(T η).coeFn_toLp 1 volume] with x hx using congrArg norm hx
  rw [heq,← mul_assoc, mul_right_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((T η).integrable.norm.const_mul _)
  filter_upwards with x
  change _ ≤ _ * ‖SchwartzMap.smulLeftCLM ℂ _ η x‖
  rw [SchwartzMap.smulLeftCLM_apply_apply hw, norm_smul, Function.comp_apply,
    Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ W x by unfold W; positivity), norm_mul]
  exact (mul_le_mul_of_nonneg_left (hu x) (norm_nonneg _)).trans (by unfold W; exact le_of_eq (by rw [show D.toNNReal.val = D from Real.coe_toNNReal _ hD]; ring))

private lemma decay (ha : Valid a) (hφ : Admissible a φ) (hw : Allowed a w)
    (s : ℝ) (hp : 0 < p) (hq : 0 < q) (F : Bool) :
    let N := fun u => mixed w s p q F (blockFun φ u)
    ∃ R : Seminorm ℂ (Test d), Continuous R ∧
      ∀ u, N u < ∞ → ∀ j η, ‖block φ j u η‖ ≤ ((2:ℝ)^j)⁻¹ * R η * (N u).toReal := by
  intro N
  obtain ⟨b,t,D,_,hD,H⟩ := pointwise ha hφ hw s hp hq F
  obtain ⟨P,hP,h⟩ := pairing (φ := φ) b t D hD
  obtain ⟨m,hm,he⟩ := reproducer hφ
  obtain ⟨k,hk⟩ := exists_nat_gt (b+1)
  obtain ⟨Q,hQ,hq'⟩ := ScaledKernels.rapid ha m hm P hP k
  refine ⟨P+Q,hP.add hQ,fun u hu j η => ?_⟩
  have hb (i) := h i u _ (N u).toReal_nonneg (H u hu i)
  rw [add_apply]
  cases j with
  | zero =>
    refine (hb 0 η).trans (mul_le_mul_of_nonneg_right ?_ (N u).toReal_nonneg)
    simp [apply_nonneg Q η]
  | succ j =>
    rw [he]
    refine (hb _ _).trans (mul_le_mul_of_nonneg_right ?_ (N u).toReal_nonneg)
    refine (mul_le_mul_of_nonneg_left (hq' _ _) (by positivity)).trans ?_
    rw [← mul_assoc, ← div_eq_mul_inv]
    apply mul_le_mul _ (le_add_of_nonneg_left (apply_nonneg P η)) (apply_nonneg Q η) (by positivity)
    rw [← Real.rpow_natCast ((2 : ℝ)^(j+1)) k, ← Real.rpow_sub (by positivity), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)

omit [NeZero d] in
lemma sub_blocks (φ : ℕ → Symbol d) (u v : WeakTempered d) :
    blockFun φ (u-v) = blockFun φ u - blockFun φ v := by
  funext j x
  rfl

omit [NeZero d] in
private lemma bounded (hp : 0 < p) (hq : 0 < q) (s : ℝ) (F : Bool) (w : Euclidean d → ℝ)
    (φ : ℕ → Symbol d) (u : ℕ → WeakTempered d) :
    let N := fun v => mixed w s p q F (blockFun φ v)
    (∀ n, N (u n) < ∞) → CauchyFor N u → ∃ M : ℝ, ∀ n, (N (u n)).toReal ≤ M := by
  intro N hf hc
  obtain ⟨k,hk⟩ := hc 1 zero_lt_one
  have hr := (power_bounds hp hq).1
  let B := 1 + N (u k) ^ power p q
  have hb : B < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    (ENNReal.rpow_lt_top_iff_of_pos hr).mpr (hf k)⟩
  have he : IsBoundedUnder (· ≤ ·) atTop (fun n => (N (u n)).toReal) := by
    refine ⟨(B ^ (power p q)⁻¹).toReal, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    apply ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by positivity) hb.ne).ne
    apply (ENNReal.le_rpow_inv_iff hr).mpr
    have T := triangle w s hp hq F (blockFun φ (u n - u k)) (blockFun φ (u k))
      (blocks_meas _ _ _) (blocks_meas _ _ _)
    have hh : blockFun φ (u n - u k) + blockFun φ (u k) = blockFun φ (u n) := by
      rw [sub_blocks,sub_add_cancel]
    rw [hh] at T
    exact T.trans (add_le_add_left (by simpa using ENNReal.rpow_le_rpow (hk n hn k le_rfl) hr.le) _)
  obtain ⟨M,hM⟩ := he.bddAbove_range
  exact ⟨M,fun n => hM (Set.mem_range_self n)⟩

private lemma geometric : HasSum (fun j : ℕ => ((2:ℝ)^j)⁻¹) 2 := by
  simpa only [inv_pow, show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 by norm_num] using
    hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)

omit [NeZero d] in
private lemma weak_limit {N : WeakTempered d → ℝ≥0∞} {u : ℕ → WeakTempered d}
    (hc : CauchyFor N u) (hf : ∀ n, N (u n) < ∞)
    {M : ℝ} (hM : ∀ n, (N (u n)).toReal ≤ M)
    {R : Seminorm ℂ (Test d)} (hR : Continuous R)
    (H : ∀ v, N v < ∞ → ∀ η : Test d, ‖v η‖ ≤ 2 * R η * (N v).toReal) :
    ∃ v : WeakTempered d, ∀ η : Test d, Tendsto (fun n => u n η) atTop (𝓝 (v η)) := by
  have hc' (η : Test d) : CauchySeq (fun n => u n η) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hs : Tendsto (fun z : ℝ≥0∞ => 2 * R η * z.toReal) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).const_mul (2 * R η)
    have pos : ∀ᶠ z in 𝓝[>] (0:ℝ≥0∞), 0 < z := self_mem_nhdsWithin
    obtain ⟨δ,hδ,hδ',hδ''⟩ := (pos.and
      (((gt_mem_nhds ENNReal.zero_lt_top).and (hs.eventually (gt_mem_nhds hε))).filter_mono
        nhdsWithin_le_nhds)).exists
    obtain ⟨k,hk⟩ := hc δ hδ
    refine ⟨k,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hnm := hk n hn m hm
    exact (H _ (hnm.trans_lt hδ') η).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ne_of_lt hδ') hnm)
        (mul_nonneg (by norm_num) (apply_nonneg R η))) hδ'')
  choose f hf' using fun η => cauchySeq_tendsto_of_complete (hc' η)
  let L : Test d →ₗ[ℂ] ℂ := linearMapOfTendsto f
    (fun n => (u n : Test d →L[ℂ] ℂ).toLinearMap) (tendsto_pi_nhds.mpr hf')
  have hL : Continuous L := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun η => norm_nonneg _) (fun η => ?_)
      (show Tendsto (fun η => 2 * R η * M) (𝓝 0) (𝓝 0) by
        simpa using ((hR.tendsto 0).const_mul 2).mul_const M)
    exact le_of_tendsto (hf' η).norm (Eventually.of_forall fun n =>
      (H _ (hf n) η).trans (mul_le_mul_of_nonneg_left (hM n)
        (mul_nonneg (by norm_num) (apply_nonneg R η))))
  exact ⟨(⟨L,hL⟩ : Test d →L[ℂ] ℂ),hf'⟩

private lemma local_uniform (ha : Valid a) (hφ : Admissible a φ) (hw : Allowed a w)
    (s : ℝ) (hp : 0 < p) (hq : 0 < q) (F : Bool)
    (u : ℕ → WeakTempered d) (v : WeakTempered d)
    (hc : Tendsto (fun n => mixed w s p q F (blockFun φ (u n - v))) atTop (𝓝 0)) (j : ℕ) :
    TendstoLocallyUniformly (fun n => blockFun φ (u n) j) (blockFun φ v j) atTop := by
  obtain ⟨b,t,D,ht,hD,H⟩ := pointwise ha hφ hw s hp hq F
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  let B := ((2:ℝ)^j)^b * (1 + (‖x‖+1)^2)^t * D
  have h : Tendsto (fun n => B * (mixed w s p q F (blockFun φ (u n - v))).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hc).const_mul B
  refine ⟨{y | ‖y‖ < ‖x‖ + 1},continuous_norm.continuousAt
    (gt_mem_nhds (lt_add_one _)),?_⟩
  filter_upwards [hc.eventually (gt_mem_nhds ENNReal.zero_lt_top),
    h.eventually (gt_mem_nhds hε)] with n hn hn' y hy
  rw [dist_comm,dist_eq_norm]
  refine (H _ hn j y).trans_lt (lt_of_le_of_lt ?_ hn')
  change ‖y‖ < ‖x‖ + 1 at hy
  unfold B
  gcongr

theorem blocks : blocksType := by
  intro d hd a ha φ hφ w hw s p q hp hq F _ N u hf hc
  obtain ⟨R,hR,H⟩ := decay ha hφ hw s hp hq F
  obtain ⟨M,hM⟩ := bounded hp hq s F w φ u hf hc
  have hsum (z : WeakTempered d) (hz : N z < ∞) (η : Test d) :
      ‖z η‖ ≤ 2 * R η * (N z).toReal :=
    (WeightedSeries.resolution ha hφ z η).norm_le_of_bounded
      ((geometric.mul_right (R η)).mul_right (N z).toReal) (fun j => H z hz j η)
  obtain ⟨v,hv⟩ := weak_limit hc hf hM hR hsum
  have hC : CauchyFor (mixed w s p q F) (fun n => blockFun φ (u n)) := by
    unfold CauchyFor at hc ⊢
    simp only [N,sub_blocks] at hc
    exact hc
  have he : ∀ᵐ x ∂spatial w p, ∀ j, Tendsto (fun n => blockFun φ (u n) j x)
      atTop (𝓝 (blockFun φ v j x)) := by
    filter_upwards with x j
    unfold blockFun
    exact hv _
  obtain ⟨_,hfin,hl⟩ := limit_of_subsequence hp hq (fun n => blocks_meas φ (u n) _)
    hf hC (u := id) tendsto_id (h := blockFun φ v) he
  have hlim : Tendsto (fun n => N (u n - v)) atTop (𝓝 0) := by
    simpa only [N,sub_blocks] using hl
  refine ⟨v,hfin,hlim,fun η => ⟨hv η,WeightedSeries.resolution ha hφ v η,?_,?_,?_⟩,
    fun j => ⟨(ScaledKernels.action φ v j).1, support_of φ j v (fun x hx =>
      subset_closure (show x ∈ Function.support (φ j).val from hx)),
      fun η => hv (transposeFilter (φ j) η),local_uniform ha hφ hw s hp hq F u v hlim j⟩⟩
  · exact fun j => ((2:ℝ)^j)⁻¹ * R η * M
  · exact ((geometric.mul_right (R η)).mul_right M).summable
  · intro n j
    exact (H _ (hf n) j η).trans (mul_le_mul_of_nonneg_left (hM n)
      (mul_nonneg (by positivity) (apply_nonneg R η)))

end JointAnalysis.AN11.WeightedComplete
