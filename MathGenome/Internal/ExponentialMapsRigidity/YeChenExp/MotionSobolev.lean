import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionSobolev
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

namespace YeChenExp

private theorem ball_subset_image_ball (h : ℂ ≃ₜ ℂ) {x : ℂ} {r d : ℝ}
    (hr : 0 < r) (hd : ∀ z ∈ Metric.sphere x r, d ≤ dist (h z) (h x)) :
    Metric.ball (h x) d ⊆ h '' Metric.ball x r := by
  intro w hw
  refine ⟨h.symm w, ?_, h.apply_symm_apply w⟩
  by_contra! hw'
  have hw'' : r ≤ dist (h.symm w) x := le_of_not_gt hw'
  let p : ℝ → ℂ := fun t => h x + t • (w - h x)
  have hp : Continuous p := by fun_prop
  have hp0 : p 0 = h x := by simp [p]
  have hp1 : p 1 = w := by simp [p]
  let q : ℝ → ℝ := fun t => dist (h.symm (p t)) x
  have hq : Continuous q := (h.symm.continuous.comp hp).dist continuous_const
  have hq0 : q 0 = 0 := by simp [q, hp0]
  have hq1 : q 1 = dist (h.symm w) x := by simp [q, hp1]
  obtain ⟨t, ht, htq⟩ := intermediate_value_Icc zero_le_one hq.continuousOn
    (show r ∈ Icc (q 0) (q 1) by rw [hq0, hq1]; exact ⟨hr.le, hw''⟩)
  have hdist : dist (p t) (h x) ≤ dist w (h x) := by
    rw [dist_eq_norm, dist_eq_norm]
    simp only [p, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hh := hd (h.symm (p t)) (Metric.mem_sphere.mpr htq)
  rw [h.apply_symm_apply] at hh
  exact (not_lt_of_ge (hh.trans hdist)) (Metric.mem_ball.mp hw)

private theorem volume_ball_eq (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr, mul_comm]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm

private theorem displacement_area (h : ℂ ≃ₜ ℂ) {x y : ℂ} {K r : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r)
    (hd : ∀ z ∈ Metric.sphere x r, dist (h y) (h x) ≤ K * dist (h z) (h x)) :
    ENNReal.ofReal (Real.pi * (dist (h y) (h x) / K) ^ 2) ≤ planeArea (h '' Metric.ball x r) := by
  have hpos : 0 < K := by linarith
  have hsub := ball_subset_image_ball h hr (fun z hz => (div_le_iff₀ hpos).2 (by
    rw [mul_comm]
    exact hd z hz))
  rw [← volume_ball_eq (h x) (div_nonneg dist_nonneg hpos.le)]
  exact measure_mono hsub

private theorem integrated_image_area (h : ℂ ≃ₜ ℂ) {R r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    (∫⁻ x in Metric.closedBall (0 : ℂ) R, planeArea (h '' Metric.ball x r) ∂planeArea) ≤
      ENNReal.ofReal (Real.pi * r ^ 2) * planeArea (h '' Metric.closedBall 0 (R + 1)) := by
  let S := Metric.closedBall (0 : ℂ) R
  let T := h '' Metric.closedBall (0 : ℂ) (R + 1)
  let F : Set (ℂ × ℂ) := {p | dist (h.symm p.2) p.1 < r}
  have hF : MeasurableSet F := ((h.symm.continuous.comp continuous_snd).dist
    continuous_fst).measurable measurableSet_Iio
  have hleft (x : ℂ) : (fun w : ℂ => (x, w)) ⁻¹' F = h '' Metric.ball x r := by
    rw [h.image_eq_preimage_symm]
    rfl
  have hright (w : ℂ) : (fun x : ℂ => (x, w)) ⁻¹' F = Metric.ball (h.symm w) r := by
    ext x
    simp [F, dist_comm, Metric.mem_ball]
  have hsub {x : ℂ} (hx : x ∈ S) : h '' Metric.ball x r ⊆ T := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z, Metric.mem_closedBall.mpr ?_, rfl⟩
    exact (dist_triangle z x 0).trans (by
      have hx' := Metric.mem_closedBall.mp hx
      have hz' := Metric.mem_ball.mp hz
      linarith)
  have hsection (x : ℂ) (hx : x ∈ S) :
      (∫⁻ w, F.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x, w) ∂(planeArea).restrict T) =
        planeArea (h '' Metric.ball x r) := by
    change (∫⁻ w, ((fun w : ℂ => (x,w)) ⁻¹' F).indicator (1 : ℂ → ℝ≥0∞) w
      ∂(planeArea).restrict T) = _
    rw [hleft, lintegral_indicator_one ((h.isOpenMap _ isOpen_ball).measurableSet),
      Measure.restrict_apply ((h.isOpenMap _ isOpen_ball).measurableSet),
      inter_eq_left.mpr (hsub hx)]
  calc
    _ = ∫⁻ x, (∫⁻ w, F.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x, w) ∂(planeArea).restrict T)
        ∂(planeArea).restrict S := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet :
            MeasurableSet S)] with x hx using (hsection x hx).symm
    _ = ∫⁻ w, (∫⁻ x, F.indicator (1 : ℂ × ℂ → ℝ≥0∞) (x, w) ∂(planeArea).restrict S)
        ∂(planeArea).restrict T :=
          lintegral_lintegral_swap (measurable_const.indicator hF).aemeasurable
    _ ≤ ∫⁻ _ : ℂ, ENNReal.ofReal (Real.pi * r ^ 2) ∂(planeArea).restrict T := by
          apply lintegral_mono
          intro w
          change (∫⁻ x, ((fun x : ℂ => (x,w)) ⁻¹' F).indicator (1 : ℂ → ℝ≥0∞) x
            ∂(planeArea).restrict S) ≤ _
          rw [hright, lintegral_indicator_one isOpen_ball.measurableSet, ← volume_ball_eq (h.symm w) hr0]
          exact Measure.restrict_le_self (s := S) _
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]


private def differenceQuotient (f : ℂ → ℂ) (v : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  t⁻¹ • (f (x + t • v) - f x)

private theorem continuous_differenceQuotient {f : ℂ → ℂ} (hf : Continuous f) (v : ℂ) (t : ℝ) :
    Continuous (differenceQuotient f v t) := by
  unfold differenceQuotient
  fun_prop

private theorem quotient_square_bound (h : ℂ ≃ₜ ℂ) {K R t : ℝ} {v : ℂ}
    (hv : ‖v‖ = 1) (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1)
    (hd : ∀ x ∈ closedBall (0 : ℂ) R,
      ∀ y ∈ sphere x t, ∀ z ∈ sphere x t, dist (h y) (h x) ≤ K * dist (h z) (h x)) :
    (∫⁻ x in closedBall (0 : ℂ) R, ENNReal.ofReal (‖differenceQuotient h v t x‖ ^ 2) ∂planeArea) ≤
      ENNReal.ofReal (K ^ 2) * planeArea (h '' closedBall 0 (R + 1)) := by
  have hK' : 0 < K := by linarith
  let a := K ^ 2 / (Real.pi * t ^ 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have haeq : a * (Real.pi * t ^ 2) = K ^ 2 := by
    dsimp [a]
    field_simp
  calc
    _ ≤ ∫⁻ x in closedBall (0 : ℂ) R, ENNReal.ofReal a * planeArea (h '' ball x t) ∂planeArea := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet :
        MeasurableSet (closedBall (0 : ℂ) R))] with x hx
      have hy : x + t • v ∈ sphere x t := by
        simp [hv, abs_of_pos ht]
      have hg := displacement_area h hK ht (hd x hx _ hy)
      have heq : ‖differenceQuotient h v t x‖ ^ 2 =
          a * (Real.pi * (dist (h (x + t • v)) (h x) / K) ^ 2) := by
        rw [differenceQuotient, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
          dist_eq_norm]
        dsimp [a]
        field_simp
      rw [heq, ENNReal.ofReal_mul ha]
      gcongr
    _ ≤ ENNReal.ofReal a *
        (ENNReal.ofReal (Real.pi * t ^ 2) * planeArea (h '' closedBall 0 (R + 1))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact integrated_image_area h ht.le ht1
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul ha, haeq]

private theorem continuous_memLp_restrict {f : ℂ → ℂ} (hf : Continuous f)
    {C : Set ℂ} (hC : IsCompact C) : MemLp f 2 (planeArea.restrict C) := by
  have := isFiniteMeasure_restrict.mpr (hC.measure_ne_top (μ := planeArea))
  obtain ⟨M, hM⟩ := (hC.image hf).isBounded.exists_norm_le
  apply (memLp_const (M : ℝ)).of_le hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
  exact (hM (f x) (mem_image_of_mem f hx)).trans (le_abs_self M)

private theorem quotient_Lp_bound (h : ℂ ≃ₜ ℂ) {K R t : ℝ} {v : ℂ}
    (hv : ‖v‖ = 1) (hK : 1 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1)
    (hd : ∀ x ∈ closedBall (0 : ℂ) R,
      ∀ y ∈ sphere x t, ∀ z ∈ sphere x t, dist (h y) (h x) ≤ K * dist (h z) (h x)) :
    let hf := continuous_memLp_restrict (continuous_differenceQuotient h.continuous v t)
      (isCompact_closedBall (0 : ℂ) R)
    ‖hf.toLp (differenceQuotient h v t)‖ ≤
      Real.sqrt ((ENNReal.ofReal (K ^ 2) * planeArea (h '' closedBall 0 (R + 1))).toReal) := by
  dsimp only
  let f := differenceQuotient h v t
  let ν := planeArea.restrict (closedBall (0 : ℂ) R)
  let hf : MemLp f 2 ν :=
    continuous_memLp_restrict (continuous_differenceQuotient h.continuous v t)
      (isCompact_closedBall (0 : ℂ) R)
  have hfin : ENNReal.ofReal (K ^ 2) * planeArea (h '' closedBall 0 (R + 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((isCompact_closedBall (0 : ℂ) (R + 1)).image h.continuous).measure_ne_top
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    hf.aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at hpow
  have hle := quotient_square_bound h hv hK ht ht1 hd
  change (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂ν) ≤ _ at hle
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hle
  rw [← hpow] at hle
  change ‖hf.toLp f‖ ≤ _
  rw [Lp.norm_toLp, Real.le_sqrt (by positivity) ENNReal.toReal_nonneg, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono hfin hle


private theorem quotient_integral_shift {f φ : ℂ → ℂ} (hf : Continuous f)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (v : ℂ) (t : ℝ) :
    (∫ x, differenceQuotient f v t x * φ x ∂planeArea) =
      ∫ x, differenceQuotient φ (-v) t x * f x ∂planeArea := by
  have hshift : (∫ x, f (x + t • v) * φ x ∂planeArea) =
      ∫ x, f x * φ (x + t • (-v)) ∂planeArea := by
    rw [← integral_add_right_eq_self _ (t • (-v))]
    simp
  have heq : (∫ x, (f (x + t • v) - f x) * φ x ∂planeArea) =
      ∫ x, f x * (φ (x + t • (-v)) - φ x) ∂planeArea := by
    simp_rw [sub_mul, mul_sub]
    rw [integral_sub, integral_sub, hshift]
    · exact (hf.mul (hφ.comp (continuous_add_const _))).integrable_of_hasCompactSupport
        (hc.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_left
    · exact (hf.mul hφ).integrable_of_hasCompactSupport hc.mul_left
    · exact ((hf.comp (continuous_add_const _)).mul hφ).integrable_of_hasCompactSupport hc.mul_left
    · exact (hf.mul hφ).integrable_of_hasCompactSupport hc.mul_left
  simp only [differenceQuotient, Algebra.smul_mul_assoc, integral_smul]
  congr 1
  simpa only [mul_comm (φ _ - φ _) (f _)] using heq

private theorem quotient_test_limit {f φ : ℂ → ℂ} (hf : Continuous f)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : ℂ) :
    Tendsto (fun t : ℝ => ∫ x, differenceQuotient f v t x * φ x ∂planeArea)
      (𝓝[>] 0) (𝓝 (-(∫ x, f x * (fderiv ℝ φ x) v ∂planeArea))) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  simp_rw [quotient_integral_shift hf hφ.continuous hc]
  have hlim :
      Tendsto (fun t : ℝ => ∫ x, differenceQuotient φ (-v) t x * f x ∂planeArea)
        (𝓝[>] 0) (𝓝 (∫ x, (fderiv ℝ φ x) (-v) * f x ∂planeArea)) := by
    let C := cthickening (‖-v‖) (tsupport φ)
    have hC : IsCompact C := hc.cthickening
    apply tendsto_integral_filter_of_dominated_convergence
      (C.indicator (fun x => ((L : ℝ) * ‖-v‖) * ‖f x‖))
    · exact Eventually.of_forall fun t =>
        ((continuous_differenceQuotient hφ.continuous (-v) t).mul hf).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx]
        calc
          ‖differenceQuotient φ (-v) t x * f x‖ =
              (t⁻¹ * ‖φ (x + t • (-v)) - φ x‖) * ‖f x‖ := by
            rw [differenceQuotient, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
          _ ≤ (t⁻¹ * ((L : ℝ) * ‖(x + t • (-v)) - x‖)) * ‖f x‖ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL.norm_sub_le _ _)
              (inv_nonneg.mpr ht.1.le)) (norm_nonneg _)
          _ = _ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
            field_simp [ht.1.ne']
      · have hz : φ x = 0 := by
          rw [← Function.notMem_support]
          exact fun hm => hx (self_subset_cthickening _ (subset_tsupport _ hm))
        have hs : φ (x + t • (-v)) = 0 := by
          rw [← Function.notMem_support]
          intro hm
          apply hx
          apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport _ hm)
          simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        simp only [differenceQuotient, hz, hs, sub_self, smul_zero, zero_mul, norm_zero,
          indicator_of_notMem hx, le_refl]
    · rw [integrable_indicator_iff hC.measurableSet]
      exact ContinuousOn.integrableOn_compact hC (by fun_prop)
    · apply Eventually.of_forall
      intro x
      exact ((hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (-v) |>.tendsto_slope_zero_right).mul tendsto_const_nhds
  simpa only [map_neg, neg_mul, mul_neg, integral_neg, mul_comm _ (f _)] using hlim


private theorem weak_limit_of_bounded_quotients {ν : Measure ℂ} {f : ℂ → ℂ} {v : ℂ}
    (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (hm : ∀ t : ℝ, MemLp (differenceQuotient f v t) 2 ν)
    (hb : ∃ B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(hm t).toLp (differenceQuotient f v t)‖ ≤ B) :
    ∃ g : ℂ → ℂ, MemLp g 2 ν ∧
      ∀ (φ : ℂ → ℂ), MemLp φ 2 ν →
        Tendsto (fun t => ∫ x, differenceQuotient f v t x * φ x ∂ν)
          (U : Filter ℝ) (𝓝 (∫ x, g x * φ x ∂ν)) := by
  let E := Lp ℂ 2 ν
  let q : ℝ → E := fun t => (hm t).toLp _
  let Q : ℝ → WeakDual ℂ E := fun t => (InnerProductSpace.toDual ℂ E (q t)).toWeakDual
  obtain ⟨B, hB⟩ := hb
  have hevent : ∀ᶠ t in (U : Filter ℝ),
      Q t ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ E) B := by
    filter_upwards [hU hB] with t ht
    change dist (InnerProductSpace.toDual ℂ E (q t)) 0 ≤ B
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map, q] using ht
  obtain ⟨G, _, hG⟩ := IsCompact.ultrafilter_le_nhds'
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) B) (U.map Q) hevent
  let g : E := (InnerProductSpace.toDual ℂ E).symm G.toStrongDual
  refine ⟨g, Lp.memLp g, ?_⟩
  intro φ hφ
  let ψ : ℂ → ℂ := fun x => star (φ x)
  have hψ : MemLp ψ 2 ν := by
    apply hφ.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simp
  let p : E := hψ.toLp ψ
  have hG' : Tendsto Q (U : Filter ℝ) (𝓝 G) := hG
  have hEval := (WeakDual.eval_continuous p).continuousAt.tendsto.comp hG'
  have hInner : Tendsto (fun t => inner ℂ p (q t)) (U : Filter ℝ) (𝓝 (inner ℂ p g)) := by
    have hh := Complex.continuous_conj.continuousAt.tendsto.comp hEval
    have hg : inner ℂ g p = G p :=
      InnerProductSpace.toDual_symm_apply
    rw [← inner_conj_symm p g, hg]
    simpa only [Function.comp_def, Q, StrongDual.toWeakDual_apply,
      InnerProductSpace.toDual_apply_apply, inner_conj_symm] using hh
  have hPair (u : E) : inner ℂ p u = ∫ x, u x * φ x ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    change p x = ψ x at hx
    rw [RCLike.inner_apply, hx]
    exact congrArg (u x * ·) (star_star (φ x))
  simp_rw [hPair] at hInner
  refine hInner.congr fun t => integral_congr_ae ?_
  filter_upwards [(hm t).coeFn_toLp] with x hx
  rw [show q t x = differenceQuotient f v t x from hx]

private theorem restrict_pairing_indicator {S T : Set ℂ} (hS : MeasurableSet S) (hST : S ⊆ T)
    (u φ : ℂ → ℂ) :
    (∫ x in T, u x * S.indicator φ x ∂planeArea) =
      ∫ x in S, u x * φ x ∂planeArea := by
  have h : (fun x => u x * S.indicator φ x) = S.indicator (fun x => u x * φ x) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  simp only [h, integral_indicator hS, Measure.restrict_restrict_of_subset hST]

/-- Limits on nested compact sets coincide because tests on the smaller set
extend by zero to the larger set. -/
private theorem weak_limits_agree {S T : Set ℂ} (hS : IsCompact S) (hST : S ⊆ T)
    {l : Filter ℝ} [l.NeBot] {q : ℝ → ℂ → ℂ} {g₁ g₂ : ℂ → ℂ}
    (hg₁ : MemLp g₁ 2 (planeArea.restrict S)) (hg₂ : MemLp g₂ 2 (planeArea.restrict T))
    (h₁ : ∀ φ, MemLp φ 2 (planeArea.restrict S) →
      Tendsto (fun t => ∫ x in S, q t x * φ x ∂planeArea) l
        (𝓝 (∫ x in S, g₁ x * φ x ∂planeArea)))
    (h₂ : ∀ φ, MemLp φ 2 (planeArea.restrict T) →
      Tendsto (fun t => ∫ x in T, q t x * φ x ∂planeArea) l
        (𝓝 (∫ x in T, g₂ x * φ x ∂planeArea))) :
    g₁ =ᵐ[planeArea.restrict S] g₂ := by
  let := isFiniteMeasure_restrict.mpr (hS.measure_ne_top (μ := planeArea))
  have hg₂' := hg₂.mono_measure (Measure.restrict_mono_set planeArea hST)
  apply ae_eq_of_integral_contDiff_smul_eq
    (hg₁.integrable (by norm_num)).locallyIntegrable (hg₂'.integrable (by norm_num)).locallyIntegrable
  intro ψ hψ _
  let φ : ℂ → ℂ := fun x => (ψ x : ℂ)
  have hφ : MemLp φ 2 (planeArea.restrict S) :=
    continuous_memLp_restrict (Complex.continuous_ofReal.comp hψ.continuous) hS
  have hφ' : MemLp (S.indicator φ) 2 (planeArea.restrict T) :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2
      (by rwa [Measure.restrict_restrict_of_subset hST])
  have hlimit := h₂ _ hφ'
  simp_rw [restrict_pairing_indicator hS.measurableSet hST] at hlimit
  simpa only [φ, Complex.real_smul, mul_comm] using tendsto_nhds_unique (h₁ _ hφ) hlimit

private theorem locallyIntegrableOn_of_locallyL2 {g : ℂ → ℂ}
    (hg : LocallyL2On Set.univ g) : LocallyIntegrableOn g Set.univ planeArea := by
  apply locallyIntegrableOn_univ.mpr
  apply locallyIntegrable_iff.mpr
  intro C hC
  let := isFiniteMeasure_restrict.mpr (hC.measure_ne_top (μ := planeArea))
  exact (hg C hC (subset_univ C)).integrable (by norm_num)

private theorem exists_weakPartial_of_distortion (h : ℂ ≃ₜ ℂ) {K : ℝ} (hK : 1 ≤ K)
    (hd : ∀ C : Set ℂ, IsCompact C → ∃ δ > (0 : ℝ),
      ∀ x ∈ C, ∀ r : ℝ, 0 < r → r < δ →
        ∀ y ∈ sphere x r, ∀ z ∈ sphere x r,
          dist (h y) (h x) ≤ K * dist (h z) (h x))
    {v : ℂ} (hv : ‖v‖ = 1) :
    ∃ g, LocallyL2On Set.univ g ∧ HasWeakPartialOn Set.univ v (h : ℂ → ℂ) g := by
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  let B (n : ℕ) := closedBall (0 : ℂ) (n : ℝ)
  have hB (n : ℕ) : IsCompact (B n) := isCompact_closedBall _ _
  have hmono {m n : ℕ} (hmn : m ≤ n) : B m ⊆ B n :=
    closedBall_subset_closedBall (by exact_mod_cast hmn)
  have hcover (S : Set ℂ) (hS : IsCompact S) : ∃ n, S ⊆ B n := by
    obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall (0 : ℂ)
    exact ⟨⌈r⌉₊, hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))⟩
  have hlocal (n : ℕ) : ∃ g : ℂ → ℂ, MemLp g 2 (planeArea.restrict (B n)) ∧
      ∀ φ : ℂ → ℂ, MemLp φ 2 (planeArea.restrict (B n)) →
        Tendsto (fun t => ∫ x in B n, differenceQuotient h v t x * φ x ∂planeArea)
          (U : Filter ℝ) (𝓝 (∫ x in B n, g x * φ x ∂planeArea)) := by
    apply weak_limit_of_bounded_quotients U hU
      (fun t => continuous_memLp_restrict (continuous_differenceQuotient h.continuous v t) (hB n))
    obtain ⟨δ, hδ, hdist⟩ := hd (B n) (hB n)
    refine ⟨Real.sqrt ((ENNReal.ofReal (K ^ 2) *
      planeArea (h '' closedBall 0 ((n : ℝ) + 1))).toReal), ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ zero_lt_one)] with t ht
    exact quotient_Lp_bound h hv hK ht.1 ((ht.2.trans_le (min_le_right _ _)).le)
      (fun x hx => hdist x hx t ht.1 (ht.2.trans_le (min_le_left _ _)))
  choose g hg hlim using hlocal
  let idx (x : ℂ) := ⌈‖x‖⌉₊
  let G (x : ℂ) := g (idx x) x
  have hglue (n : ℕ) : G =ᵐ[planeArea.restrict (B n)] g n := by
    have hagree (m : ℕ) : ∀ᵐ x ∂planeArea, x ∈ B m → m ≤ n → g m x = g n x := by
      by_cases hm : m ≤ n
      · have heq := weak_limits_agree (hB m) (hmono hm) (hg m) (hg n) (hlim m) (hlim n)
        filter_upwards [(ae_restrict_iff' (hB m).measurableSet).1 heq] with x hx hxm _
        exact hx hxm
      · exact Eventually.of_forall fun _ _ h => (hm h).elim
    filter_upwards [ae_restrict_mem (hB n).measurableSet,
      ae_mono Measure.restrict_le_self (ae_all_iff.2 hagree)] with x hx h
    exact h (idx x) (by simpa [B] using Nat.le_ceil ‖x‖)
      (Nat.ceil_le.mpr (by simpa [B] using hx))
  have hG : LocallyL2On Set.univ G := by
    intro S hS _
    obtain ⟨n, hn⟩ := hcover S hS
    exact (MemLp.ae_eq (hglue n).symm (hg n)).mono_measure (Measure.restrict_mono_set planeArea hn)
  refine ⟨G, hG, isOpen_univ, locallyIntegrableOn_of_locallyL2 ?_,
    locallyIntegrableOn_of_locallyL2 hG, ?_⟩
  · exact fun C hC _ => continuous_memLp_restrict h.continuous hC
  intro φ hφ
  rcases hφ with ⟨hφ, hc, _⟩
  obtain ⟨n, hn⟩ := hcover (tsupport φ) hc
  have hpair (u : ℂ → ℂ) :
      (∫ x in B n, u x * φ x ∂planeArea) = ∫ x, u x * φ x ∂planeArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [show φ x = 0 from Function.notMem_support.mp
        (fun hxs => hx (hn (subset_tsupport _ hxs))), mul_zero]
  have hl := hlim n φ (continuous_memLp_restrict hφ.continuous (hB n))
  simp_rw [hpair] at hl
  have heq := tendsto_nhds_unique hl ((quotient_test_limit h.continuous hφ hc v).mono_left hU)
  rw [Measure.restrict_univ, ← heq, ← hpair G, ← hpair (g n)]
  apply integral_congr_ae
  filter_upwards [hglue n] with x hx using congrArg (fun w => w * φ x) hx

theorem metricDistortion_sobolev : Specs.YeChenExp.MotionSobolev.metricDistortion_sobolev_type := by
  intro h K hK hd
  obtain ⟨dx, hdx, hx⟩ := exists_weakPartial_of_distortion h hK hd (v := 1) (by simp)
  obtain ⟨dy, hdy, hy⟩ := exists_weakPartial_of_distortion h hK hd (v := Complex.I) (by simp)
  exact ⟨dx, dy, (fun C hC _ => continuous_memLp_restrict h.continuous hC), hdx, hdy, hx, hy⟩

end YeChenExp
