import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_UNIFORM_CONTOUR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_CUBIC_DIVISION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RayEstimate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RayMoments
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.HomotopyIntegrals
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Complex Set Metric D12Complex
open Specs.JointExpansions.AN15 (rayIntegral rayDir rayWeight)
open Specs.JointExpansions.AN15.Division
namespace JointExpansions.AN15.Contour
open Airy Rays
open private ray_properties from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral
set_option maxHeartbeats 800000

private lemma dirs : rayDir 1 = uPlus ∧ rayDir (-1) = uMinus := by
  unfold rayDir uPlus uMinus
  rw [show I * (Real.pi : ℂ) / 3 = ↑(Real.pi/3 : ℝ) * I by push_cast; ring,
    show -I * (Real.pi : ℂ) / 3 = ↑(-(Real.pi/3) : ℝ) * I by push_cast; ring,
    exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin]
  simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

theorem exterior : Exterior := by
  intro T inst μ φ b v L z M g D hl _ hi hm hg
  let K := Real.exp (L * D.re) * weight L z * Real.exp (-g * L)
  have hk : 0 ≤ K := by unfold K weight; positivity
  have h : ∀ᵐ x ∂μ, ‖exp (L * φ x) * b x * v x‖ ≤ K * (‖b x‖ * ‖v x‖) := by
    filter_upwards [hg] with x hx
    rw [norm_mul, norm_mul, norm_exp, re_ofReal_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold K weight
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ L by linarith)])
  apply (norm_integral_le_of_norm_le (hi.const_mul K) h).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hm hk).trans_eq (by unfold K; ring)

open intervalIntegral in
theorem transfer : Transfer := by
  intro a ρ L z D Ω φ b X γ τ hr hp hb hd ha he ht hx J
  obtain ⟨hγ,hτ,H,hH,h0,h1,hs,hend⟩ := hd
  let F := fun x => exp (L * φ x) * b x
  have hf : HolomorphicOn Ω F :=
    ⟨hp.1, fun x h => ((hp.2 x h).const_mul (L : ℂ)).cexp.mul (hb.2 x h)⟩
  have defm := HomotopyIntegrals.fixed_endpoint_integral Ω F hf γ τ hγ hτ H hH h0 h1 hs hend
  have ct : ContinuousOn F τ.trace := (HomotopyIntegrals.continuousOn_of_holomorphic hf).mono hτ
  let g := fun r : ℝ => F (τ r) * deriv τ r
  have hi : IntervalIntegrable g volume (-ρ) ρ := by
    rw [← ha, ← he]
    exact C1Partition.parameter_integrable τ.path τ.partition F ct
  have hd' (x : ℝ) (q : ℂ) (h : ∀ᶠ y in nhds x, τ y = X (y*q))
      (hn : OnRays ρ ((x : ℂ)*q)) :
      g x = exp (L * D) * (factor L z (x*q) * a (x*q,z) * q) := by
    obtain ⟨hdx,hφ,ha'⟩ := hx _ hn
    have der : HasDerivAt τ (deriv X (x*q) * (1*q)) x :=
      (hdx.differentiableAt.hasDerivAt.comp (x:ℂ)
        ((hasDerivAt_id' (x:ℂ)).mul_const q)).comp_ofReal.congr_of_eventuallyEq
          (show τ =ᶠ[nhds x] (fun y : ℝ => X (y*q)) from h)
    unfold g F factor
    rw [der.deriv, Filter.EventuallyEq.eq_of_nhds (show τ =ᶠ[nhds x] (fun y : ℝ => X (y*q)) from h),
      hφ, ha', mul_add, exp_add]
    ring
  let G := fun (q : ℂ) (r : ℝ) => factor L z (r*q) * a (r*q,z) * q
  have plus : (∫ x in (0:ℝ)..ρ, g x) = exp (L*D) * ∫ x in (0:ℝ)..ρ, G uPlus x := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr_Ioo_of_le hr.le
    intro r hr'
    apply hd' r uPlus _ ⟨r, Ioo_subset_Icc_self hr', .inl rfl⟩
    filter_upwards [Icc_mem_nhds hr'.1 hr'.2] with y hy
    exact (ht y hy).1
  have minus : (∫ x in -ρ..0, g x) = -exp (L*D) * ∫ x in (0:ℝ)..ρ, G uMinus x := by
    have e := integral_comp_neg (a := 0) (b := ρ) g
    rw [neg_zero] at e
    rw [← intervalIntegral.integral_const_mul, ← e]
    apply integral_congr_Ioo_of_le hr.le
    intro r hr'
    have hh : ∀ᶠ y : ℝ in nhds (-r), τ y = X (y * -uMinus) := by
      filter_upwards [Icc_mem_nhds (neg_lt_neg hr'.2) (neg_lt_zero.mpr hr'.1)] with y hy
      simpa using (ht (-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩).2
    change g (-r) = _
    rw [hd' (-r) (-uMinus) hh (by exact ⟨r, Ioo_subset_Icc_self hr', .inr (by simp)⟩)]
    simp [G]
  have eq : J = exp (L*D) * localInt a ρ L z := by
    change γ.integral F = _
    rw [defm, PiecewiseC1Path.integral,
      C1Partition.integral_eq_intervalIntegral τ.path τ.partition F ct, ha, he]
    change (∫ x in -ρ..ρ, g x) = _
    have h0r : -ρ ≤ 0 := by linarith
    rw [← integral_add_adjacent_intervals
      (hi.mono_set (c := -ρ) (d := 0) (by rw [uIcc_of_le h0r, uIcc_of_le (h0r.trans hr.le)]; exact Icc_subset_Icc le_rfl hr.le))
      (hi.mono_set (by rw [uIcc_of_le hr.le, uIcc_of_le (h0r.trans hr.le)]; exact Icc_subset_Icc h0r le_rfl)), plus, minus, localInt, rayIntegral,
      dirs.1, dirs.2]
    unfold G
    ring
  refine ⟨eq,fun S E h => ?_⟩
  rw [eq, ← mul_sub, norm_mul, norm_exp, re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

private lemma inside {ρ R : ℝ} (hr : ρ < R) {u : ℂ} (hu : u = uPlus ∨ u = uMinus)
    (r : ℝ) (h : r ∈ Icc 0 ρ) : (r:ℂ)*u ∈ ball (0 : ℂ) R := by
  simp [mem_ball, (ray_properties hu).2, abs_of_nonneg h.1, h.2.trans_lt hr]

private lemma linear {ρ R : ℝ} (hp : 0 < ρ) (hr : ρ < R)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (ball 0 R)) (hg : ContinuousOn g (ball 0 R))
    (c : ℂ) :
    rayIntegral ρ (fun t => f t + c * g t) = rayIntegral ρ f + c * rayIntegral ρ g := by
  have one (u : ℂ) (hu : u = uPlus ∨ u = uMinus) :
      (∫ r in (0:ℝ)..ρ, (f (r*u) + c * g (r*u)) * u) =
        (∫ r in (0:ℝ)..ρ, f (r*u)*u) + c * ∫ r in (0:ℝ)..ρ, g (r*u)*u := by
    have hi (k : ℂ → ℂ) (hk : ContinuousOn k (ball 0 R)) :
        IntervalIntegrable (fun r : ℝ => k (r*u)*u) volume 0 ρ := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hp.le]
      exact (hk.comp (by fun_prop : ContinuousOn (fun r : ℝ => (r:ℂ)*u) (Icc 0 ρ))
        (inside hr hu)).mul continuousOn_const
    simp only [add_mul, mul_assoc c]
    rw [intervalIntegral.integral_add (hi f hf) ((hi g hg).const_mul c),
      intervalIntegral.integral_const_mul]
  unfold rayIntegral
  rw [dirs.1, dirs.2, one _ (.inl rfl), one _ (.inr rfl)]
  ring

private lemma moment {ρ : ℝ} (hp : 0 < ρ) (L z : ℝ) (k : ℕ) :
    rayIntegral ρ (fun t => factor L z t * t^k) = truncated ρ L z k := by
  have hi (u : ℂ) : IntegrableOn (radial L z k u) (Ioc 0 ρ) := by
    have hc : Continuous (radial L z k u) := by
      unfold radial factor Specs.JointExpansions.AN15.cubicPhase
      fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold rayIntegral truncated
  rw [dirs.1, dirs.2, intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_of_le hp.le,
    integral_sub (hi _) (hi _)]
  simp only [radial, mul_comm, mul_assoc]

private lemma parts {ρ R d L z : ℝ} (hp : 0 < ρ) (hr : ρ < R)
    (hl : 1 ≤ L) (hz : ‖(z:ℂ)‖ < d)
    {a b H : Amp} {A B : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a (domain R d)) (hb : AnalyticOnNhd ℂ b (domain R d))
    (hs : divides R d a A B H) (hn : ∀ p, b p = deriv (fun t => H (t,p.2)) p.1) :
    localInt a ρ L z + (-A z) * truncated ρ L z 0 + (-B z) * truncated ρ L z 1 +
      (L:ℂ)⁻¹ * localInt b ρ L z =
      (L:ℂ)⁻¹ * (factor L z (ρ*uPlus) * H (ρ*uPlus,z) -
        factor L z (ρ*uMinus) * H (ρ*uMinus,z)) := by
  let f := fun t : ℂ => factor L z t * a (t,z)
  let g := fun k : ℕ => fun t : ℂ => factor L z t * t^k
  let h := fun t : ℂ => factor L z t * b (t,z)
  let F := fun t : ℂ => (L:ℂ)⁻¹ * (factor L z t * H (t,z))
  let k := fun t => f t + -A z * g 0 t + -B z * g 1 t + (L:ℂ)⁻¹ * h t
  have cf : Continuous (factor L z) := by
    unfold factor Specs.JointExpansions.AN15.cubicPhase
    fun_prop
  have ca (w : Amp) (hw : AnalyticOnNhd ℂ w (domain R d)) :
      ContinuousOn (fun t : ℂ => factor L z t * w (t,z)) (ball 0 R) :=
    cf.continuousOn.mul (hw.continuousOn.comp
      (by fun_prop : ContinuousOn (fun t : ℂ => (t,(z:ℂ))) (ball 0 R))
      (fun _ ht => ⟨ht,mem_ball_zero_iff.mpr hz⟩))
  have cg (i : ℕ) : ContinuousOn (g i) (ball 0 R) := (cf.mul (continuous_id.pow i)).continuousOn
  have c1 := (ca a ha).add ((continuousOn_const (c := -A z)).mul (cg 0))
  have c2 := c1.add ((continuousOn_const (c := -B z)).mul (cg 1))
  have ck : ContinuousOn k (ball 0 R) := c2.add (continuousOn_const.mul (ca b hb))
  have dk (t : ℂ) (ht : t ∈ ball (0:ℂ) R) : HasDerivAt F (k t) t := by
    have dh : DifferentiableAt ℂ (fun x => H (x,z)) t :=
      (hs.2.2.1 (t,z) ⟨ht,mem_ball_zero_iff.mpr hz⟩).differentiableAt.comp t
        (differentiableAt_id.prodMk (differentiableAt_const (z:ℂ)))
    have dp : HasDerivAt (factor L z) (factor L z t * (L * (t^2-z))) t := by
      have e : HasDerivAt (cubicPhase z) (t^2-z) t := by
        convert (((hasDerivAt_id' t).pow 3).div_const (3:ℂ)).sub
          ((hasDerivAt_id' t).const_mul (z:ℂ)) using 1
        · rfl
        norm_num
      exact (e.const_mul (L:ℂ)).cexp
    convert (dp.mul dh.hasDerivAt).const_mul (L:ℂ)⁻¹ using 1
    unfold k f g h
    rw [hs.2.2.2 t z (mem_ball_zero_iff.mp ht) hz, hn]
    have ne : (L:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    simp only [pow_zero,pow_one]
    field_simp
    ring
  have leg (u : ℂ) (hu : u = uPlus ∨ u = uMinus) :
      (∫ x in (0:ℝ)..ρ, k (x*u)*u) = F (ρ*u) - F 0 := by
    simpa only [zero_add,ofReal_zero,zero_mul] using
      line ck dk 0 u hp.le (fun x hx => by rw [zero_add]; exact inside hr hu x hx)
  have eq : rayIntegral ρ k = F (ρ*uPlus) - F (ρ*uMinus) := by
    rw [rayIntegral, dirs.1, dirs.2, leg _ (.inl rfl), leg _ (.inr rfl)]
    ring
  unfold k at eq
  rw [linear (f := fun t => f t + -A z * g 0 t + -B z * g 1 t) (g := h) hp hr c2 (ca b hb),
    linear (f := fun t => f t + -A z * g 0 t) hp hr c1 (cg 1),
    linear (f := f) hp hr (ca a ha) (cg 0)] at eq
  unfold g F at eq
  rw [moment hp, moment hp, ← mul_sub] at eq
  exact eq

private lemma absorb (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 1 ≤ L →
      Real.exp (-c * L) ≤ K * L ^ (-(N:ℝ) - 1/3) := by
  let n := N+1
  refine ⟨(n.factorial:ℝ) / c^n, by positivity, ?_⟩
  intro L hl
  have hp : 0 < L := by linarith
  have hm : Real.exp (-c * L) ≤ (n.factorial:ℝ) / c^n * L ^ (-(n:ℝ)) := by
    rw [neg_mul, Real.exp_neg, Real.rpow_neg hp.le, Real.rpow_natCast]
    have h := Real.pow_div_factorial_le_exp (c*L) (mul_nonneg hc.le hp.le) n
    rw [mul_pow] at h
    field_simp at h ⊢
    nlinarith
  exact hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
    (by unfold n; push_cast; linarith)) (by positivity))

private lemma scaleEq (N : ℕ) {L : ℝ} (hl : 1 ≤ L) (z : ℝ) :
    ‖(-(L:ℂ)⁻¹)^N‖ * (rayWeight L z * L ^ (-1/3:ℝ)) = scale N L z := by
  have hp : 0 < L := by linarith
  have e : rayWeight L z = weight L z := by
    unfold rayWeight weight
    rw [Real.rpow_div_two_eq_sqrt _ (le_max_right _ _)]
    norm_cast
    congr 1
    ring
  rw [e, norm_pow, norm_neg, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hp,
    scale, sub_eq_add_neg, Real.rpow_add hp, Real.rpow_neg hp.le, Real.rpow_natCast,
    inv_pow, neg_div]
  ring

private lemma invBound {L : ℝ} (hl : 1 ≤ L) : ‖(L:ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hl)]
  exact inv_le_one_of_one_le₀ hl

private lemma accumulate {R d ρ δ : ℝ} (hp : 0 < ρ) (hr : ρ < R)
    (hd : 0 < δ) (hz : δ < min d (ρ^2/100))
    (f H : ℕ → Amp) (A B : Coeff)
    (hf : ∀ j, AnalyticOnNhd ℂ (f j) (domain R d) ∧
      step R d (f j) (A j) (B j) (H j) ∧
      ∀ p, f (j+1) p = deriv (fun t => H j (t,p.2)) p.1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧
      ∀ L z : ℝ, 1 ≤ L → |z| ≤ δ →
      ‖localInt (f 0) ρ L z - series A B n L z - (-(L:ℂ)⁻¹)^n * localInt (f n) ρ L z‖ ≤
        K * (weight L z * Real.exp (-c*L)) := by
  obtain ⟨hd',hs⟩ := lt_min_iff.mp hz
  obtain ⟨C,c,hC,hc,hm⟩ := rayMoments ρ δ hp hd hs
  refine ⟨c,hc,?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro L z hl h
    simp only [series, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul,
      sub_self, norm_zero]
    unfold weight
    positivity
  | succ n ih =>
    obtain ⟨K,hK,hk⟩ := ih
    have dv := (hf n).2.1.1
    let Z := closedBall (0:ℂ) δ
    let T := closedBall (0:ℂ) ρ
    have cz : IsCompact Z := isCompact_closedBall _ _
    have ct : IsCompact T := isCompact_closedBall _ _
    obtain ⟨U,hu⟩ := cz.exists_bound_of_continuousOn
      (dv.1.continuousOn.mono (closedBall_subset_ball hd'))
    obtain ⟨V,hv⟩ := cz.exists_bound_of_continuousOn
      (dv.2.1.continuousOn.mono (closedBall_subset_ball hd'))
    obtain ⟨W,hw⟩ := (ct.prod cz).exists_bound_of_continuousOn
      (dv.2.2.1.continuousOn.mono (prod_mono (closedBall_subset_ball hr)
        (closedBall_subset_ball hd')))
    refine ⟨K + (|U| + |V| + 2*|W|)*C, by positivity, ?_⟩
    intro L z hl h
    have mz : (z:ℂ) ∈ Z := by simpa [Z, mem_closedBall] using h
    have p := parts hp hr hl (mem_ball_zero_iff.mp (closedBall_subset_ball hd' mz))
      (hf n).1 (hf (n+1)).1 dv (hf n).2.2
    let D := weight L z * Real.exp (-c*L)
    have hD : 0 ≤ D := by unfold D weight; positivity
    obtain ⟨e0,e1,eb⟩ := hm L z hl h
    let endpt := fun u : ℂ => factor L z (ρ*u) * H n (ρ*u,z)
    have ep (u : ℂ) (hu' : u = uPlus ∨ u = uMinus) : ‖endpt u‖ ≤ C*D*|W| := by
      have mt : (ρ:ℂ)*u ∈ T := by simp [T,mem_closedBall,(ray_properties hu').2,abs_of_pos hp]
      rw [show endpt u = _ from rfl, norm_mul]
      exact mul_le_mul (eb u hu') ((hw _ ⟨mt,mz⟩).trans (le_abs_self _))
        (norm_nonneg _) (by positivity)
    have bd : ‖(L:ℂ)⁻¹ * (endpt uPlus - endpt uMinus)‖ ≤ C*D*|W| + C*D*|W| := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (invBound hl)).trans
        ((norm_sub_le _ _).trans (add_le_add (ep _ (.inl rfl)) (ep _ (.inr rfl))))
    let w : ℂ := ↑(L ^ (2/3:ℝ) * z)
    let x := truncated ρ L z 0 - 2 * Real.pi * I * ↑(L ^ (-1/3:ℝ)) * Ai w
    let y := truncated ρ L z 1 - (-2 * Real.pi * I * ↑(L ^ (-2/3:ℝ)) * deriv Ai w)
    have ax : ‖A n z * x‖ ≤ |U| * (C*D) := by
      rw [norm_mul]
      exact mul_le_mul ((hu _ mz).trans (le_abs_self _)) e0 (norm_nonneg _) (abs_nonneg _)
    have by' : ‖B n z * y‖ ≤ |V| * (C*D) := by
      rw [norm_mul]
      exact mul_le_mul ((hv _ mz).trans (le_abs_self _)) e1 (norm_nonneg _) (abs_nonneg _)
    let q := -(L:ℂ)⁻¹
    have err : ‖localInt (f n) ρ L z - term A B n L z - q * localInt (f (n+1)) ρ L z‖ ≤
        (|U| + |V| + 2*|W|)*C * D := by
      have eq : localInt (f n) ρ L z - term A B n L z - q * localInt (f (n+1)) ρ L z =
          A n z * x + B n z * y + (L:ℂ)⁻¹ * (endpt uPlus - endpt uMinus) := by
        unfold endpt
        rw [← p]
        simp only [term,q,x,y,w]
        ring
      rw [eq]
      refine (norm_add_le _ _).trans ((add_le_add
        ((norm_add_le _ _).trans (add_le_add ax by')) bd).trans_eq ?_)
      ring
    have qq : ‖q^n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (by unfold q; rw [norm_neg]; exact invBound hl)
    have eq : series A B (n+1) L z = series A B n L z + q^n * term A B n L z :=
      Finset.sum_range_succ _ _
    rw [eq, show (-(L:ℂ)⁻¹) = q from rfl, pow_succ, add_mul]
    refine le_trans (le_of_eq (congrArg norm (show _ =
      (localInt (f 0) ρ L z - series A B n L z - q^n * localInt (f n) ρ L z) +
      q^n * (localInt (f n) ρ L z - term A B n L z - q * localInt (f (n+1)) ρ L z)
      from by ring))) ?_
    refine (norm_add_le _ _).trans (add_le_add (hk L z hl h) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) qq).trans err

theorem expansion : Expansion := by
  intro a R η ρ δ ha hp hr hd hz
  obtain ⟨hη,hs⟩ := lt_min_iff.mp hz
  have hR := hp.trans hr
  have hδ : δ < R^2 := by nlinarith
  obtain ⟨d,h1,h2⟩ := exists_between (lt_min hη hδ)
  obtain ⟨de,dr⟩ := lt_min_iff.mp h2
  have ha' : AnalyticOnNhd ℂ a (domain R d) :=
    ha.mono (prod_mono (Subset.refl _) (ball_subset_ball de.le))
  obtain ⟨f,A,B,H,h0,hf⟩ := cubicDivision R d hR (hd.trans h1) dr a ha'
  refine ⟨d,f,A,B,H,h1,de.le,dr,h0,hf,?_⟩
  intro N _
  obtain ⟨c,hc,hacc⟩ := accumulate hp hr hd (lt_min h1 hs) f H A B hf
  obtain ⟨K,hK,hk⟩ := hacc N
  obtain ⟨P,hP,hp'⟩ := absorb N hc
  obtain ⟨M,hM,hm⟩ := rayEstimate (f N) R d ρ δ (hf N).1 hp hr hd (lt_min h1 hs)
  refine ⟨K*P + M,by positivity,?_⟩
  intro L z hl h
  have e := hk L z hl h
  rw [h0] at e
  have r : ‖(-(L:ℂ)⁻¹)^N * localInt (f N) ρ L z‖ ≤ M * scale N L z := by
    rw [norm_mul, ← scaleEq N hl z, mul_left_comm M, ← mul_assoc M]
    exact mul_le_mul_of_nonneg_left (hm L z hl h) (norm_nonneg _)
  rw [add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (e.trans ?_) r)
  have hw : 0 ≤ weight L z := (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp' L hl) hw) hK.le).trans_eq
    (by unfold scale; ring)

end JointExpansions.AN15.Contour
