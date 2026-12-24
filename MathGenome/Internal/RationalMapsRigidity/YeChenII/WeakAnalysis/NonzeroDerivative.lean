import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.NonzeroDerivative
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.SmoothResolvent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcbeurling
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Liouville

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace YeChenII.NonzeroDerivative

open DiskSpec QcSpec CauchyKernelSpec MultiplierL2Spec ResolventSpec NonzeroDerivativeSpec

local instance : planeArea.IsOpenPosMeasure :=
  inferInstanceAs (volume : Measure ℂ).IsOpenPosMeasure

private def wirtinger (s : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (planePartial 1 f z + s * planePartial Complex.I f z) / 2

private theorem dz_eq (f : ℂ → ℂ) : planeDz f = wirtinger (-Complex.I) f := by
  funext z
  simp only [planeDz, wirtingerZ, wirtinger, neg_mul, sub_eq_add_neg]

private theorem dbar_eq (f : ℂ → ℂ) : planeDbar f = wirtinger Complex.I f := rfl

private theorem smooth_wirtinger {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (s : ℂ) :
    ContDiff ℝ ∞ (wirtinger s f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact ((hd.clm_apply contDiff_const).add
    (contDiff_const.mul (hd.clm_apply contDiff_const))).div_const 2

private theorem support_wirtinger (f : ℂ → ℂ) (s : ℂ) :
    tsupport (wirtinger s f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra h
  exact hz (by simp [wirtinger, planePartial, fderiv_of_notMem_tsupport ℝ h])

private theorem diff {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

private theorem wirtinger_add {f g : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (s : ℂ) (z : ℂ) :
    wirtinger s (f + g) z = wirtinger s f z + wirtinger s g z := by
  simp only [wirtinger, planePartial, fderiv_add (hf z) (hg z),
    add_apply]
  ring

private theorem wirtinger_sub {f g : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (s : ℂ) (z : ℂ) :
    wirtinger s (f - g) z = wirtinger s f z - wirtinger s g z := by
  simp only [wirtinger, planePartial, fderiv_sub (hf z) (hg z),
    sub_apply]
  ring

private theorem wirtinger_const (s c z : ℂ) : wirtinger s (fun _ => c) z = 0 := by
  simp [wirtinger, planePartial]

private theorem wirtinger_mul {f g : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (s : ℂ) (z : ℂ) :
    wirtinger s (f * g) z = wirtinger s f z * g z + f z * wirtinger s g z := by
  simp only [wirtinger, planePartial, fderiv_mul (hf z) (hg z),
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem wirtinger_exp_neg {f : ℂ → ℂ} (hf : Differentiable ℝ f) (s z : ℂ) :
    wirtinger s (fun x => Complex.exp (-f x)) z =
      -(Complex.exp (-f z) * wirtinger s f z) := by
  have he := ((Complex.hasDerivAt_exp (-f z)).hasFDerivAt.restrictScalars ℝ).comp z
    ((hf z).hasFDerivAt.neg)
  have h (v : ℂ) : planePartial v (fun x => Complex.exp (-f x)) z =
      Complex.exp (-f z) * (-planePartial v f z) := by
    change fderiv ℝ (Complex.exp ∘ (-f)) z v = _
    rw [he.fderiv]
    simp [planePartial, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  simp only [wirtinger, h]
  ring

private theorem partial_wirtinger {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (s e z : ℂ) :
    planePartial e (wirtinger s f) z =
      ((fderiv ℝ (fderiv ℝ f) z e) 1 + s * (fderiv ℝ (fderiv ℝ f) z e) Complex.I) / 2 := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd := hfd.differentiable (by simp)
  have h (v : ℂ) : HasFDerivAt (planePartial v f)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z (hd z).hasFDerivAt
  have hh := (((h 1).add ((h Complex.I).const_mul s)).mul_const (2 : ℂ)⁻¹).fderiv
  simp only [Pi.add_apply] at hh
  change fderiv ℝ (fun x => (planePartial 1 f x + s * planePartial Complex.I f x) / 2) z e = _
  simp only [div_eq_mul_inv]
  rw [hh]
  simp [smul_eq_mul, mul_comm, mul_left_comm]
  ring

private theorem dbar_dz_commute {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    planeDbar (planeDz f) z = planeDz (planeDbar f) z := by
  have hs := (hf.contDiffAt (x := z)).isSymmSndFDerivAt
    (show minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) by simp)
    (1 : ℂ) Complex.I
  -- Expand only the outer operators so the inner derivative formula matches.
  rw [dbar_eq, dz_eq f, dz_eq (planeDbar f), dbar_eq f]
  change (planePartial 1 (wirtinger (-Complex.I) f) z +
      Complex.I * planePartial Complex.I (wirtinger (-Complex.I) f) z) / 2 =
    (planePartial 1 (wirtinger Complex.I f) z +
      -Complex.I * planePartial Complex.I (wirtinger Complex.I f) z) / 2
  simp only [partial_wirtinger hf, hs]
  ring

private theorem complex_diff_at {f : ℂ → ℂ} (hf : Differentiable ℝ f) {z : ℂ}
    (h : planeDbar f z = 0) : DifferentiableAt ℂ f z := by
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hf z, ?_⟩
  have h' := (div_eq_zero_iff.mp h).resolve_right (by norm_num : (2 : ℂ) ≠ 0)
  change fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I = 0 at h'
  have hh := congrArg (Complex.I * ·) h'
  simpa [mul_add, ← mul_assoc, Complex.I_mul_I, smul_eq_mul] using
    (sub_eq_zero.mp (show Complex.I * fderiv ℝ f z 1 - fderiv ℝ f z Complex.I = 0 from
      by simpa [mul_add, ← mul_assoc, Complex.I_mul_I, sub_eq_add_neg] using hh)).symm

private theorem transform_decays {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Decays (transform f) := by
  obtain ⟨R, hR, C, hC, h⟩ := CauchyKernel.smooth_transform_decay f hf hfc
  exact ⟨R, hR, C, hC, fun z hz => (h z hz).1⟩

private theorem cutoff_identity {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hdec : Decays f)
    (hz : MemLp (planeDz f) 2 planeArea) (hb : MemLp (planeDbar f) 2 planeArea) :
    hz.toLp (planeDz f) = beurling (hb.toLp (planeDbar f)) := by
  obtain ⟨R, hR, C, hC, h⟩ := hdec
  exact MultiplierL2.decaying_derivatives beurling MultiplierL2.fourier_beurling f hf
    ⟨C, R + 1, hC, by linarith, fun z hz => h z (by linarith)⟩ hz hb

private theorem potential_equation {b β f : ℂ → ℂ} {u : PlaneL2}
    (hb : Continuous b) (hβ : Continuous β) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hae : f =ᵐ[planeArea] u)
    (hs : Solves beurling b β u) :
    ∀ z, planeDbar (transform f) z = b z + β z * planeDz (transform f) z := by
  obtain ⟨hT, hdb⟩ := CauchyKernel.smooth_transform f hf hfc
  obtain ⟨hz, hm⟩ := CauchyKernel.smooth_transform_derivatives_L2 f hf hfc
  have hLp : hm.toLp (planeDbar (transform f)) = u :=
    Lp.ext (hm.coeFn_toLp.trans (by rwa [hdb]))
  have hS := cutoff_identity hT (transform_decays hf hfc) hz hm
  rw [hLp] at hS
  have he : (beurling u : ℂ → ℂ) =ᵐ[planeArea] planeDz (transform f) :=
    hS ▸ hz.coeFn_toLp
  have hEq : (planeDbar (transform f)) =ᵐ[planeArea]
      (fun z => b z + β z * planeDz (transform f) z) := by
    rw [hdb]
    filter_upwards [hae, hs, he] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  exact congrFun (Measure.eq_of_ae_eq hEq (by rw [dbar_eq]; exact (smooth_wirtinger hT _).continuous)
    (hb.add (hβ.mul (by rw [dz_eq]; exact (smooth_wirtinger hT _).continuous))))

private theorem tends_to_zero {f : ℂ → ℂ} (h : Decays f) :
    Tendsto f (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, _, C, _, hbound⟩ := h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg (f z)) ?_
    ((tendsto_norm_cocompact_atTop (E := ℂ)).const_div_atTop C)
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with z hz
  exact hbound z hz

private theorem homogeneous_zero {β Q : ℂ → ℂ} {k : ℝ}
    (hβc : HasCompactSupport β) (hk : ∀ z, ‖β z‖ ≤ k) (hk' : k < 1)
    (hQ : ContDiff ℝ ∞ Q) (hQdec : Decays Q)
    (heq : ∀ z, planeDbar Q z = β z * planeDz Q z) : Q = 0 := by
  have hdbs : ContDiff ℝ ∞ (planeDbar Q) := by
    rw [dbar_eq]
    exact smooth_wirtinger hQ _
  have hdbc : HasCompactSupport (planeDbar Q) := by
    apply hβc.mono'
    intro z hz
    by_contra hn
    exact hz (by rw [heq, image_eq_zero_of_notMem_tsupport hn, zero_mul])
  -- Subtract the Cauchy potential. The difference is entire and tends to zero.
  let T := transform (planeDbar Q)
  obtain ⟨hT, hTb⟩ := CauchyKernel.smooth_transform (planeDbar Q) hdbs hdbc
  have hhol : Differentiable ℂ (Q - T) := by
    intro z
    apply complex_diff_at ((diff hQ).sub (diff hT))
    rw [dbar_eq, wirtinger_sub (diff hQ) (diff hT), ← dbar_eq, ← dbar_eq, hTb, sub_self]
  have hQt : Q = T := by
    have ht : Tendsto (Q - T) (cocompact ℂ) (𝓝 0) := by
      change Tendsto (fun z => Q z - transform (planeDbar Q) z) (cocompact ℂ) (𝓝 0)
      simpa only [sub_zero] using
        (tends_to_zero hQdec).sub (tends_to_zero (transform_decays hdbs hdbc))
    have hh := hhol.eq_const_of_tendsto_cocompact ht
    exact sub_eq_zero.mp (show Q - T = 0 from hh)
  obtain ⟨hz, hb⟩ : MemLp (planeDz Q) 2 planeArea ∧ MemLp (planeDbar Q) 2 planeArea := by
    rw [hQt]
    exact CauchyKernel.smooth_transform_derivatives_L2 (planeDbar Q) hdbs hdbc
  have hL := cutoff_identity hQ hQdec hz hb
  have hn : ‖hz.toLp (planeDz Q)‖ = ‖hb.toLp (planeDbar Q)‖ := by
    rw [hL, Qcbeurling.beurling_isometric]
  have hbound : ‖hb.toLp (planeDbar Q)‖ ≤ k * ‖hz.toLp (planeDz Q)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hz.coeFn_toLp, hb.coeFn_toLp] with z h₁ h₂
    rw [h₁, h₂, heq, norm_mul]
    exact mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _)
  have hbzero : hb.toLp (planeDbar Q) = 0 := by
    rw [← norm_eq_zero]
    by_contra hnz
    have hp : 0 < ‖hb.toLp (planeDbar Q)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
    rw [hn] at hbound
    nlinarith [mul_pos (sub_pos.mpr hk') hp]
  have hbae : planeDbar Q =ᵐ[planeArea] (0 : ℂ → ℂ) := by
    have h := hb.coeFn_toLp
    rw [hbzero] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 planeArea)
  have hbpt := Measure.eq_of_ae_eq hbae hdbs.continuous continuous_zero
  have hd : Differentiable ℂ Q := fun z => complex_diff_at (diff hQ) (congrFun hbpt z)
  exact hd.eq_const_of_tendsto_cocompact (tends_to_zero hQdec)

private theorem dz_id (z : ℂ) : planeDz (id : ℂ → ℂ) z = 1 := by
  norm_num [planeDz, wirtingerZ, planePartial, Complex.I_mul_I]

private theorem dbar_id (z : ℂ) : planeDbar (id : ℂ → ℂ) z = 0 := by
  simp [planeDbar, wirtingerBar, planePartial, Complex.I_mul_I]

private theorem integrating_factor_decay {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Decays (fun z => Complex.exp (-transform g z) * (1 + planeDz (transform f) z) - 1) := by
  obtain ⟨R, hR, A, hA, hF⟩ := CauchyKernel.smooth_transform_decay f hf hfc
  obtain ⟨S, hS, B, hB, hG⟩ := transform_decays hg hgc
  refine ⟨max (max R S) (max 1 B), by positivity, 3 * A + 2 * B, by positivity, ?_⟩
  intro z hz
  have hr := (le_max_left R S |>.trans (le_max_left (max R S) (max 1 B))).trans_lt hz
  have hs := (le_max_right R S |>.trans (le_max_left (max R S) (max 1 B))).trans_lt hz
  have h₁ := (le_max_left 1 B |>.trans (le_max_right (max R S) (max 1 B))).trans_lt hz
  have hBz := (le_max_right 1 B |>.trans (le_max_right (max R S) (max 1 B))).trans_lt hz
  have hp : 0 < ‖z‖ := by linarith
  have hsmall : ‖-transform g z‖ ≤ 1 := by
    rw [norm_neg]
    exact (hG z hs).trans ((div_le_iff₀ hp).mpr (by linarith))
  let e := Complex.exp (-transform g z)
  have hed : ‖e - 1‖ ≤ 2 * (B / ‖z‖) :=
    (Complex.norm_exp_sub_one_le hsmall).trans (by rw [norm_neg]; gcongr; exact hG z hs)
  have he : ‖e‖ ≤ 3 := calc
    ‖e‖ = ‖(e - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖e - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 := by
      have h := Complex.norm_exp_sub_one_le hsmall
      change ‖e - 1‖ ≤ _ at h
      simp only [norm_one]
      linarith
  have hAz : A / ‖z‖ ^ 2 ≤ A / ‖z‖ :=
    div_le_div_of_nonneg_left hA hp (by nlinarith)
  change ‖e * (1 + planeDz (transform f) z) - 1‖ ≤ _
  rw [show e * (1 + planeDz (transform f) z) - 1 =
    e * planeDz (transform f) z + (e - 1) by ring]
  calc
    _ ≤ ‖e‖ * ‖planeDz (transform f) z‖ + ‖e - 1‖ := by
      simpa only [norm_mul] using norm_add_le (e * planeDz (transform f) z) (e - 1)
    _ ≤ 3 * (A / ‖z‖) + 2 * (B / ‖z‖) := by
      exact add_le_add (mul_le_mul he ((hF z hr).2.trans hAz) (norm_nonneg _) (by norm_num)) hed
    _ = _ := by ring

private theorem jacobian_wirtinger (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖wirtingerZ (L 1) (L Complex.I)‖ ^ 2 -
      ‖wirtingerBar (L 1) (L Complex.I)‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  norm_num [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, wirtingerZ, wirtingerBar,
    Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem smooth_principal_derivative : smooth_principal_derivative_type := by
  intro β k hβ hβc hk hk'
  have hβz : ContDiff ℝ ∞ (planeDz β) := by
    rw [dz_eq]
    exact smooth_wirtinger hβ _
  have hβzc : HasCompactSupport (planeDz β) := by
    rw [dz_eq]
    exact hβc.of_isClosed_subset (isClosed_tsupport _) (support_wirtinger β _)
  obtain ⟨u, f, hsol, _, hf, hae, hfsub⟩ :=
    SmoothResolvent.smooth_solution beurling MultiplierL2.fourier_beurling β β k hβ hβc hβ hβc hk hk'
  obtain ⟨u₂, g, hsol₂, _, hg, hae₂, hgsub⟩ :=
    SmoothResolvent.smooth_solution beurling MultiplierL2.fourier_beurling (planeDz β) β k
      hβz hβzc hβ hβc hk hk'
  have hfc := (hβc.union hβc).of_isClosed_subset (isClosed_tsupport f) hfsub
  have hgc := (hβzc.union hβc).of_isClosed_subset (isClosed_tsupport g) hgsub
  let T := transform f
  let H : ℂ → ℂ := id + T
  let w := transform g
  have hT := (CauchyKernel.smooth_transform f hf hfc).1
  have hw := (CauchyKernel.smooth_transform g hg hgc).1
  have hH : ContDiff ℝ ∞ H := contDiff_id.add hT
  have hHz (z : ℂ) : planeDz H z = 1 + planeDz T z := by
    rw [dz_eq, show H = id + T from rfl, wirtinger_add differentiable_id (diff hT),
      ← dz_eq, ← dz_eq, dz_id]
  have hHb (z : ℂ) : planeDbar H z = β z * planeDz H z := by
    have h := potential_equation hβ.continuous hβ.continuous hf hfc hae hsol z
    rw [dbar_eq, show H = id + T from rfl, wirtinger_add differentiable_id (diff hT),
      ← dbar_eq, ← dbar_eq, dbar_id, zero_add, h, hHz]
    ring
  have hwe (z : ℂ) : planeDbar w z - β z * planeDz w z = planeDz β z := by
    have h := potential_equation hβz.continuous hβ.continuous hg hgc hae₂ hsol₂ z
    change planeDbar w z = planeDz β z + β z * planeDz w z at h
    rw [h]
    ring
  let v := planeDz H
  have hv : ContDiff ℝ ∞ v := by
    change ContDiff ℝ ∞ (planeDz H)
    rw [dz_eq]
    exact smooth_wirtinger hH _
  have hve (z : ℂ) : planeDbar v z = planeDz β z * v z + β z * planeDz v z := by
    have hEq : planeDbar H = β * v := funext hHb
    change planeDbar (planeDz H) z = _
    rw [dbar_dz_commute hH, hEq, dz_eq (β * v), wirtinger_mul (diff hβ) (diff hv),
      ← dz_eq, ← dz_eq]
  let e : ℂ → ℂ := fun z => Complex.exp (-w z)
  let Q : ℂ → ℂ := e * v - 1
  have he : ContDiff ℝ ∞ e := hw.neg.cexp
  have hQ : ContDiff ℝ ∞ Q := (he.mul hv).sub contDiff_const
  have hQeq (z : ℂ) : planeDbar Q z = β z * planeDz Q z := by
    have hE (s : ℂ) : wirtinger s e z = -(e z * wirtinger s w z) :=
      wirtinger_exp_neg (diff hw) s z
    have hQw (s : ℂ) : wirtinger s Q z =
        -(e z * wirtinger s w z) * v z + e z * wirtinger s v z := by
      change wirtinger s (e * v - (fun _ => 1)) z = _
      rw [wirtinger_sub ((diff he).mul (diff hv)) (differentiable_const _),
        wirtinger_mul (diff he) (diff hv), hE]
      rw [wirtinger_const, sub_zero]
    rw [dbar_eq, dz_eq, hQw, hQw, ← dbar_eq w, ← dbar_eq v, ← dz_eq w, ← dz_eq v,
      hve, sub_eq_iff_eq_add.mp (hwe z)]
    ring
  obtain ⟨R, hR, hβR⟩ := hβc.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hQhol : DifferentiableOn ℂ Q {z | R < ‖z‖} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply complex_diff_at (diff hQ)
    have hzero : β z = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      (not_lt_of_ge (le_of_lt hz)) (by simpa using hβR hs)
    simp [hQeq, hzero]
  have hQdec : Decays Q := by
    have hEq : Q = fun z => Complex.exp (-transform g z) * (1 + planeDz T z) - 1 := by
      funext z
      change e z * planeDz H z - 1 = _
      rw [hHz]
    rw [hEq]
    exact integrating_factor_decay hf hfc hg hgc
  have hQzero := homogeneous_zero hβc hk hk' hQ hQdec hQeq
  have hExp (z : ℂ) : planeDz H z = Complex.exp (w z) := by
    have h := congrFun hQzero z
    change Complex.exp (-w z) * planeDz H z - 1 = 0 at h
    rw [sub_eq_zero, Complex.exp_neg, inv_mul_eq_div, div_eq_iff (Complex.exp_ne_zero _),
      one_mul] at h
    exact h
  have hdec : Decays (fun z => H z - z) := by
    simpa [H, T, add_comm] using transform_decays hf hfc
  refine ⟨u, u₂, f, g, H, w, hsol, hsol₂, hf, hg, hfc, hgc, hae, hae₂, rfl, rfl,
    hH, hw, hHb, hwe, hdec, ⟨hQeq, ⟨R, hR, hQhol⟩, hQdec, hQzero⟩, hExp, ?_⟩
  intro z
  have hj : (fderiv ℝ H z).det = (1 - ‖β z‖ ^ 2) * ‖planeDz H z‖ ^ 2 := by
    calc
      _ = ‖planeDz H z‖ ^ 2 - ‖planeDbar H z‖ ^ 2 := jacobian_wirtinger _
      _ = _ := by rw [hHb, norm_mul]; ring
  refine ⟨?_, hj⟩
  rw [hj, hExp]
  have hβlt := (hk z).trans_lt hk'
  have hp : 0 < 1 - ‖β z‖ ^ 2 := by nlinarith [norm_nonneg (β z)]
  exact mul_pos hp (pow_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) 2)

end YeChenII.NonzeroDerivative
