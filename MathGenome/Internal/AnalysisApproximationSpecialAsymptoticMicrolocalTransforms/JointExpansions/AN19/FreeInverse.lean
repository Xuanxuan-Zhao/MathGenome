import MathGenome.Internal.FourierSobolev.P102.U4.SchwartzRestriction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FreeInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GreenData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.LaplaceFundamental

noncomputable section
open MeasureTheory Set Filter
open Complex (I)
open scoped ContDiff
namespace JointExpansions.AN19.FreeInverse

private abbrev e (i : Fin 3) : E 3 := EuclideanSpace.single i 1
/-- The radial flux r²G′(r) extends smoothly to zero. -/
private def flux (k : ℂ) (r : ℝ) :=
  Complex.exp (I*k*r) * (I*k*r - 1) / (4 * Real.pi)
private def grad (k : ℂ) (i : Fin 3) (x : E 3) :=
  flux k ‖x‖ * ((x i : ℂ) / (‖x‖ : ℂ)^3)

private lemma grad_local (k : ℂ) (i : Fin 3) :
    LocallyIntegrable (grad k i) volume := by
  have h : LocallyIntegrable (fun x : E 3 => (x i : ℂ) / (‖x‖ : ℂ)^3) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 2) (C := 1) ?_ ?_ ?_ ?_
    · norm_num [E]
    · norm_num [E]
    · filter_upwards [] with x
      by_cases hx : x = 0
      · simp [hx]
      have hp := norm_pos_iff.mpr hx
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
        one_mul, Real.rpow_neg hp.le, Real.rpow_two]
      field_simp
      exact PiLp.norm_apply_le x i
    · apply Measurable.aestronglyMeasurable
      fun_prop
  exact h.continuous_mul (g := fun x => flux k ‖x‖) (by unfold flux; fun_prop)

private lemma grad_line (k : ℂ) (i : Fin 3) (x : E 3) (hx : x ≠ 0) :
    HasLineDerivAt ℝ (greenKernel k) (grad k i x) x (e i) := by
  have hr : HasDerivAt (fun t : ℝ => ‖x + t • e i‖) (x i / ‖x‖) 0 := by
    have hn : WithLp.ofLp x ≠ 0 := fun h => hx (congrArg (WithLp.toLp 2) h)
    exact ExpandedFA.PartIV.LaplaceFundamental.radius_hasLineDerivAt (WithLp.ofLp x) hn i
  have hc := hr.ofReal_comp
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hx)
  have h := ((hc.const_mul (I*k)).cexp).div (hc.const_mul (4 * (Real.pi : ℂ)))
    (by simp [hn, Real.pi_ne_zero])
  change HasDerivAt (fun t : ℝ => greenKernel k (x + t • e i)) _ 0
  convert h using 1 <;> try rfl
  simp only [grad, flux, zero_smul, add_zero, Complex.ofReal_div]
  field_simp

private lemma ibp (k : ℂ) (i : Fin 3) (g g' : E 3 → ℂ)
    (h₁ : Integrable (fun x => greenKernel k x * g x))
    (h₂ : Integrable (fun x => greenKernel k x * g' x))
    (h₃ : Integrable (fun x => grad k i x * g x))
    (hg : ∀ x, HasLineDerivAt ℝ g (g' x) x (e i)) :
    ∫ x, greenKernel k x * g' x = - ∫ x, grad k i x * g x := by
  obtain ⟨j,hj⟩ := exists_ne i
  let cut := fun (f : E 3 → ℂ) (x : E 3) => if x j = 0 then 0 else f x
  have ha : ∀ᵐ x : E 3, x j ≠ 0 :=
    (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ => volume) j 0)
  have he (f u : E 3 → ℂ) :
      (fun x => f x * u x) =ᵐ[volume] fun x => cut f x * u x :=
    ha.mono fun x hx => by simp [cut,hx]
  have hd (x : E 3) : HasLineDerivAt ℝ (cut (greenKernel k)) (cut (grad k i) x) x (e i) := by
    have ht (t : ℝ) : (x + t • e i) j = x j := by
      simp [e, hj]
    unfold HasLineDerivAt
    by_cases hx : x j = 0
    · simpa [cut,ht,hx] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    · simpa [cut,ht,hx,HasLineDerivAt] using grad_line k i x
        (fun h => hx (by simp [h]))
  rw [integral_congr_ae (he _ g'), integral_congr_ae (he _ g)]
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := cut (greenKernel k)) (f' := cut (grad k i))
    (g := g) (g' := g') (v := e i)
    (h₃.congr (he _ _)) (h₂.congr (he _ _)) (h₁.congr (he _ _))
    (fun x _ => hd x) (fun x _ => hg x)

private def P (i : Fin 3) (φ : E 3 → ℂ) (x : E 3) := fderiv ℝ φ x (e i)
private def density (k : ℂ) (φ : E 3 → ℂ) (x : E 3) :=
  (∑ i, grad k i x * P i φ x) - greenKernel k x * (k^2 * φ x)

/-- After one integration by parts the radial density is the derivative of
    the flux times the test function along the ray. -/
private lemma along (k : ℂ) (φ : E 3 → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (θ : E 3) (ht : ‖θ‖ = 1) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 • density k φ (r • θ) = φ 0 / (4 * Real.pi) := by
  let f := fun r : ℝ => flux k r * φ (r • θ)
  have hc : ContDiff ℝ 1 f := by
    unfold f flux
    have hor : ContDiff ℝ 1 (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
    exact ContDiff.mul (by fun_prop) ((hφ.of_le (by simp)).comp (contDiff_id.smul contDiff_const))
  have hf : HasCompactSupport f :=
    (hs.comp_isClosedEmbedding (isClosedEmbedding_smul_left
      (show θ ≠ 0 by intro h; simp [h] at ht))).mul_left
  have hsum : ∑ i : Fin 3, θ i • e i = θ := by
    ext j
    simp [e, Pi.single_apply]
  have he (r : ℝ) : (∑ i, (θ i : ℂ) * P i φ (r • θ)) = fderiv ℝ φ (r • θ) θ := by
    simpa only [map_sum, map_smul, Complex.real_smul, P] using
      congrArg (fderiv ℝ φ (r • θ)) hsum
  rw [← show -f 0 = φ 0 / (4 * Real.pi) by simp [f, flux, div_eq_mul_inv, mul_comm],
    ← HasCompactSupport.integral_Ioi_deriv_eq hc hf]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd := (hasDerivAt_id' r).ofReal_comp
  have hflux := ((((hd.const_mul (I*k)).cexp).mul
    ((hd.const_mul (I*k)).sub_const 1)).div_const (4 * (Real.pi : ℂ)))
  have hφ' := (hφ.differentiable (by simp) (r • θ)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).smul_const θ)
  rw [show deriv f r = _ from (hflux.mul hφ').deriv]
  have hg (i : Fin 3) : grad k i (r • θ) * P i φ (r • θ) =
      (flux k r * r / (r : ℂ)^3) * ((θ i : ℂ) * P i φ (r • θ)) := by
    simp only [grad, norm_smul, ht, mul_one, Real.norm_eq_abs, abs_of_pos hp,
      PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  simp only [density, hg, ← Finset.mul_sum, he r, greenKernel, norm_smul, ht, mul_one,
    Real.norm_eq_abs, abs_of_pos hp, Complex.real_smul, Complex.ofReal_pow, flux,
    Complex.ofReal_one, one_smul, Function.comp_apply]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma P_reg (i : Fin 3) {φ : E 3 → ℂ} (hc : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (P i φ) :=
  (hc.fderiv_right (by simp)).clm_apply contDiff_const

private lemma twice (i : Fin 3) (φ : E 3 → ℂ) (hφ : ContDiff ℝ ∞ φ) (x : E 3) :
    D i (D i φ) x = -P i (P i φ) x := by
  change -I * fderiv ℝ (fun y => -I * P i φ y) x (e i) = _
  rw [fderiv_const_mul ((P_reg i hφ).differentiable (by simp) x)]
  simp [P, ← mul_assoc, ← pow_two, Complex.I_sq]

theorem fundamentalSolution : Expected.fundamentalSolution := by
  intro k φ hφ hs
  have hc : ContDiff ℝ ∞ φ := hφ
  have hl : LocallyIntegrable (greenKernel k) volume := GreenData.greenKernelLocallyIntegrable k
  have hP (i : Fin 3) : HasCompactSupport (P i φ) := hs.fderiv_apply ℝ _
  have h₂ (i : Fin 3) : Integrable (fun x => greenKernel k x * P i (P i φ) x) :=
    hl.integrable_smul_right_of_hasCompactSupport (P_reg i (P_reg i hc)).continuous
      ((hP i).fderiv_apply ℝ _)
  have h₃ (i : Fin 3) : Integrable (fun x => grad k i x * P i φ x) :=
    (grad_local k i).integrable_smul_right_of_hasCompactSupport (P_reg i hc).continuous (hP i)
  have h₄ : Integrable (fun x => greenKernel k x * (k^2 * φ x)) :=
    hl.integrable_smul_right_of_hasCompactSupport (continuous_const.mul hc.continuous)
      (hs.mul_left (f := fun _ => k^2))
  have hb (i : Fin 3) := ibp k i (P i φ) (P i (P i φ))
    (hl.integrable_smul_right_of_hasCompactSupport (P_reg i hc).continuous (hP i))
    (h₂ i) (h₃ i) (fun x =>
      ((P_reg i hc).differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
  have hi : Integrable (density k φ) :=
    (integrable_finsetSum Finset.univ (fun i _ => h₃ i)).sub h₄
  unfold testPairing euclideanVolume
  calc
    _ = ∫ x, density k φ x := by
      simp only [twice _ φ hc, Finset.sum_neg_distrib, mul_sub, mul_neg, Finset.mul_sum, density]
      rw [integral_sub (f := fun x => -∑ i, greenKernel k x * P i (P i φ) x) (integrable_finsetSum Finset.univ (fun i _ => h₂ i)).neg h₄,
        integral_sub (integrable_finsetSum Finset.univ (fun i _ => h₃ i)) h₄, integral_neg,
        integral_finsetSum Finset.univ (fun i _ => h₂ i), integral_finsetSum Finset.univ (fun i _ => h₃ i)]
      simp [hb]
    _ = _ := by
      rw [ExpandedFA.PartIV.LaplaceFundamental.integral_polar_coordinates (by decide) _ hi]
      have ha : (volume : Measure (E 3)).toSphere.real univ = 4 * Real.pi := by
        rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
        simp [E, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
        ring
      simp_rw [show 3 - 1 = (2 : ℕ) by decide, fun θ : Metric.sphere (0 : E 3) 1 =>
        along k φ hc hs θ.val (by simp)]
      rw [integral_const, ha, Complex.real_smul]
      push_cast
      field_simp

open LineDeriv P102.Specs.U3.TemperedFourier
open private W W_apply w cancel R member from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private U T base repr from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev

private abbrev S := SchwartzTests 3
private def A (k : ℂ) (φ : S) : S :=
  -(∑ i : Fin 3, ∂_{e i} (∂_{e i} φ)) - k^2 • φ

private lemma A_apply (k : ℂ) (φ : S) (x : E 3) :
    A k φ x = (∑ i, D i (D i φ) x) - k^2 * φ x := by
  simp only [A, sub_apply, neg_apply, sum_apply,
    smul_apply, smul_eq_mul, twice _ φ (φ.smooth ⊤),
    Finset.sum_neg_distrib]
  congr 1

private lemma reg (f : spaceL2) (φ : S) : R 3 f φ = testPairing f φ := by
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul,testPairing,euclideanVolume,mul_comm]

private lemma hat (f : spaceL2) (φ : S) :
    R 3 f (fourierSchwartz 3 φ) = R 3 (U 3 f) φ := by
  have h := congrArg (fun u : Tempered 3 => u φ) (base f)
  change R 3 f (fourierSchwartz 3 (W (↑(0:ℕ)) φ)) = _ at h
  rwa [show W (↑(0:ℕ)) φ = φ by ext; simp [W_apply,w]] at h

private lemma hatA (k : ℂ) (u : spaceL2) (φ : S) :
    R 3 u (A k (fourierSchwartz 3 φ)) =
      R 3 (U 3 u) (W 2 φ) - (1+k^2) * R 3 (U 3 u) φ := by
  have hj (j : Fin 3) :
      R 3 u (∂_{e j} (∂_{e j} (fourierSchwartz 3 φ))) =
      -R 3 (U 3 u) (P102.U3.coordinateMul j (P102.U3.coordinateMul j φ)) := by
    have h := congrArg (fun v : Tempered 3 => v φ)
      (TemperedTransform.identities [j,j] (regularLp_value u)).1
    change R 3 u (-∂_{P102.U3.coordinateVector j} (-∂_{P102.U3.coordinateVector j} (fourierSchwartz 3 φ))) =
      I * (I * R 3 u (fourierSchwartz 3
        (P102.U3.coordinateMul j (P102.U3.coordinateMul j φ)))) at h
    rw [show P102.U3.coordinateVector j = e j by simp [P102.U3.coordinateVector, e]] at h
    rw [hat] at h
    simpa [← mul_assoc, ← pow_two, Complex.I_sq] using h
  have hw : W 2 φ = φ + ∑ j : Fin 3, P102.U3.coordinateMul j (P102.U3.coordinateMul j φ) := by
    ext x
    rw [W_apply, w, rho, Real.rpow_two, Real.sq_sqrt (by positivity)]
    simp only [
      EuclideanSpace.real_norm_sq_eq, add_apply, sum_apply,
      P102.U3.coordinateMul_apply, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
      Complex.ofReal_pow, add_mul, one_mul, Finset.sum_mul]
    simp only [sq, mul_assoc]
  rw [hw, A, map_sub, map_neg, map_sum, map_smul, map_add, map_sum, hat]
  simp only [hj, Finset.sum_neg_distrib, smul_eq_mul]
  ring

private lemma multiplier (m : E 3 → ℂ) (hm : Continuous m) (C : ℝ) (hb : ∀ x, ‖m x‖ ≤ C) :
    ∃ M : spaceL2 →L[ℂ] spaceL2, ∀ f : spaceL2, ∀ᵐ x, M f x = m x * f x := by
  have hi (f : spaceL2) : MemLp (fun x => m x * f x) 2 volume := by
    refine ((Lp.memLp f).const_mul (C : ℂ)).of_le
      (hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [norm_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self C)) (norm_nonneg _)
  let M : spaceL2 →ₗ[ℂ] spaceL2 := {
    toFun := fun f => (hi f).toLp _
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(hi (f+g)).coeFn_toLp, Lp.coeFn_add f g,
        Lp.coeFn_add ((hi f).toLp _) ((hi g).toLp _), (hi f).coeFn_toLp,
        (hi g).coeFn_toLp] with x h a b c d
      simp only [h,a,b,Pi.add_apply,c,d,mul_add]
    map_smul' := by
      intro a f
      apply Lp.ext
      filter_upwards [(hi (a • f)).coeFn_toLp, Lp.coeFn_smul a f,
        Lp.coeFn_smul a ((hi f).toLp _), (hi f).coeFn_toLp] with x h b c d
      simp only [RingHom.id_apply,h,b,c,Pi.smul_apply,d,smul_eq_mul]
      ring }
  have he (f : spaceL2) : ∀ᵐ x, M f x = m x * f x := (hi f).coeFn_toLp
  refine ⟨M.mkContinuous C (fun f => Lp.norm_le_mul_norm_of_ae_le_mul ?_), he⟩
  filter_upwards [he f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private lemma w2 (x : E 3) : w 2 x = 1 + (‖x‖ : ℂ)^2 := by
  simp [w,rho, Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖^2)]

private lemma weight_iff (u g : spaceL2) :
    (∀ φ : S, R 3 u (W 2 φ) = R 3 g φ) ↔ ∀ᵐ x, w 2 x * u x = g x := by
  constructor
  · intro h
    have inv (x : E 3) : w (-2) x = (1 + (‖x‖ : ℂ)^2)⁻¹ := by
      simp [w,rho, Real.rpow_neg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖x‖^2)]
    obtain ⟨M,hM⟩ := multiplier (w (-2)) (by
      simp_rw [show (w (-2) : E 3 → ℂ) = _ from funext inv]
      fun_prop (disch := intro x; exact_mod_cast (by positivity : (1:ℝ)+‖x‖^2 ≠ 0))) 1
      (fun x => by
        rw [inv, norm_inv, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by simp))
    have eq : u = M g := by
      apply (show Function.Injective (R 3) from
        LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot)
      ext φ
      have hh := h (W (-2) φ)
      rw [show W 2 (W (-2) φ) = φ by
        ext x; rw [W_apply, W_apply, ← mul_assoc, mul_comm (w 2 x), cancel, one_mul]] at hh
      rw [hh, reg, reg]
      apply integral_congr_ae
      filter_upwards [hM g] with x hx
      rw [hx,W_apply]
      ring
    rw [eq]
    filter_upwards [hM g] with x hx
    rw [hx, ← mul_assoc, mul_comm (w 2 x), cancel, one_mul]
  · intro h φ
    rw [reg, reg]
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [← hx,W_apply]
    ring

private def weakEq (k : ℂ) (f u : spaceL2) :=
  ∀ φ : S, R 3 f φ = R 3 u (A k φ)

/-- Testing against Fourier transforms converts the weak equation into
    a pointwise multiplier identity. Weighting by ρ⁻² keeps both sides in L². -/
private lemma spectral (k : ℂ) (f u : spaceL2) :
    weakEq k f u ↔ ∀ᵐ x, ((‖x‖ : ℂ)^2 - k^2) * U 3 u x = U 3 f x := by
  let g := U 3 f + (1+k^2) • U 3 u
  have hg (φ : S) : R 3 g φ = R 3 (U 3 f) φ + (1+k^2) * R 3 (U 3 u) φ := by
    unfold g
    rw [map_add,map_smul]
    rfl
  have ha : weakEq k f u ↔ ∀ φ : S, R 3 (U 3 u) (W 2 φ) = R 3 g φ := by
    constructor
    · intro h φ
      have hh := h (fourierSchwartz 3 φ)
      rw [hat,hatA] at hh
      rw [hg,hh,sub_add_cancel]
    · intro h ψ
      obtain ⟨φ,rfl⟩ : ∃ φ, fourierSchwartz 3 φ = ψ := by
        refine ⟨inverseFourierSchwartz 3 ψ, ?_⟩
        ext x
        rw [TemperedTransform.forward_apply,TemperedTransform.inverse_apply,
          (FourierScale.schwartz ψ).2.2.2.1]
      rw [hat,hatA,h,hg,add_sub_cancel_right]
  rw [ha,weight_iff]
  apply eventually_congr
  filter_upwards [Lp.coeFn_add (U 3 f) ((1+k^2) • U 3 u),
    Lp.coeFn_smul (1+k^2) (U 3 u)] with x hx hy
  simp only [g,hx,Pi.add_apply,hy,Pi.smul_apply,smul_eq_mul,w2]
  constructor <;> intro h <;> linear_combination h

private lemma domain (k : ℂ) (f u : spaceL2) (h : weakEq k f u) :
    inSchrodingerDomain u := by
  let g := U 3 f + (1+k^2) • U 3 u
  have he : T 2 (regularLp_value u) = R 3 g := by
    ext φ
    have hh := h (fourierSchwartz 3 φ)
    rw [hat,hatA] at hh
    change R 3 u (fourierSchwartz 3 (W (↑(2:ℕ)) φ)) = R 3 (U 3 f + (1+k^2) • U 3 u) φ
    rw [hat, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul,hh,sub_add_cancel]
    norm_num
  refine ⟨regularLp_value u, ?_, reg u⟩
  rw [← (repr 2 _ _).mp he]
  exact_mod_cast member (↑(2:ℕ)) g

private lemma denom (k : ℂ) (hk : 0 < k.im) (x : E 3) :
    k.im^2 ≤ ‖(‖x‖ : ℂ)^2 - k^2‖ := by
  rw [sq_sub_sq, norm_mul,sq]
  apply mul_le_mul _ _ hk.le (norm_nonneg _)
  · simpa [abs_of_pos hk] using Complex.abs_im_le_norm ((‖x‖ : ℂ) + k)
  · simpa [abs_of_pos hk] using Complex.abs_im_le_norm ((‖x‖ : ℂ) - k)

private lemma solve (k : ℂ) (hk : 0 < k.im) :
    ∃ B : spaceL2 →L[ℂ] spaceL2, ∀ f u, weakEq k f u ↔ B f = u := by
  have hn (x : E 3) : (‖x‖ : ℂ)^2 - k^2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (denom k hk x))
  obtain ⟨M,hM⟩ := multiplier (fun x : E 3 => ((‖x‖ : ℂ)^2 - k^2)⁻¹)
    (Continuous.inv₀ (by fun_prop) hn) (k.im^2)⁻¹
    (fun x => by rw [norm_inv]; exact inv_anti₀ (by positivity) (denom k hk x))
  refine ⟨(U 3).symm.toContinuousLinearMap.comp (M.comp (U 3).toContinuousLinearMap), fun f u => ?_⟩
  rw [spectral]
  change _ ↔ (U 3).symm (M (U 3 f)) = u
  rw [ContinuousLinearEquiv.symm_apply_eq]
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h,hM (U 3 f)] with x hx hy
    rw [hy,← hx,inv_mul_cancel_left₀ (hn x)]
  · intro h
    rw [← h]
    filter_upwards [hM (U 3 f)] with x hx
    rw [hx,mul_inv_cancel_left₀ (hn x)]

private lemma greenL2 (k : ℂ) (hk : 0 < k.im) : MemLp (greenKernel k) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (f := greenKernel k) (μ := volume)
    (GreenData.greenKernelLocallyIntegrable k).aestronglyMeasurable).mpr
  let F := fun r : ℝ => ‖Complex.exp (I*k*r) / (4 * Real.pi * (r : ℂ))‖ ^ 2
  change Integrable (fun x : E 3 => F ‖x‖) volume
  rw [integrable_fun_norm_addHaar volume (f := F)]
  refine ((integrableOn_exp_mul_Ioi (a := -k.im * 2) (by linarith) 0).div_const
    ((4 * Real.pi)^2)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  simp only [F, E, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, norm_div,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub]
  norm_num
  rw [div_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ) * -(k.im*r) = -(k.im * 2 * r) by ring]
  field_simp

private abbrev L : S →L[ℂ] spaceL2 := SchwartzMap.toLpCLM ℂ ℂ 2 volume

private lemma pairL (φ ψ : S) : R 3 (L φ) ψ = ∫ x, φ x * ψ x := by
  rw [reg]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  exact congrArg (· * ψ x) hx

private lemma weakA (k : ℂ) (φ : S) : weakEq k (L (A k φ)) (L φ) := by
  intro ψ
  have he (i : Fin 3) : R 3 (L (∂_{e i} (∂_{e i} φ))) ψ =
      R 3 (L φ) (∂_{e i} (∂_{e i} ψ)) := by
    rw [pairL,pairL,SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left φ,
        SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (∂_{e i} φ), neg_neg]
  simp only [A,map_sub,map_neg,map_sum,map_smul,sub_apply,neg_apply,sum_apply,smul_apply,he]

private def op (k : ℂ) : S →L[ℂ] S :=
  -(∑ i : Fin 3, (lineDerivOpCLM ℂ S (e i)).comp (lineDerivOpCLM ℂ S (e i))) -
    k^2 • ContinuousLinearMap.id ℂ S

private lemma op_apply (k : ℂ) (φ : S) : op k φ = A k φ := by
  simp only [op, sub_apply,neg_apply,sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,A]
  rfl

open P102.U4 (testToSchwartzCLM testToSchwartz_denseRange)
private abbrev J := testToSchwartzCLM 3 ℂ

/-- A vector orthogonal to the image of compact tests has conjugate solving
    the homogeneous equation, so the inverse graph forces it to vanish. -/
private lemma dense (k : ℂ) (B : spaceL2 →L[ℂ] spaceL2)
    (hB : ∀ f u, weakEq k f u ↔ B f = u) :
    DenseRange (fun ψ => L (A k (J ψ))) := by
  let C := (L.comp (op k)).comp J
  have ht : (LinearMap.range C.toLinearMap).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro v hv
    have hz (φ : S) : R 3 (star v) φ = inner ℂ v (L φ) := by
      rw [reg,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_star v, φ.coeFn_toLp 2 volume] with x hx hy
      change star v x * φ x = inner ℂ (v x) (φ.toLp 2 volume x)
      simp [hx,hy,mul_comm]
    have he : weakEq k 0 (star v) := by
      have heq : (fun φ : S => R 3 0 φ) = fun φ : S => R 3 (star v) (op k φ) := by
        apply (testToSchwartz_denseRange 3 ℂ).equalizer
          (R 3 0).continuous ((R 3 (star v)).continuous.comp (op k).continuous)
        funext ψ
        change R 3 0 (J ψ) = R 3 (star v) (op k (J ψ))
        rw [hz,map_zero]
        exact ((Submodule.mem_orthogonal' _ _).mp hv (C ψ) ⟨ψ,rfl⟩).symm
      intro φ
      simpa only [op_apply] using congrFun heq φ
    have hh := (hB _ _).mp he
    rw [map_zero] at hh
    change v = 0
    apply Lp.ext
    filter_upwards [Lp.coeFn_star v, Lp.coeFn_zero ℂ 2 (volume : Measure (E 3))] with x hx hz
    rw [← hh, hz] at hx
    simpa [hz] using congrArg star hx.symm
  intro f
  have hm : f ∈ (LinearMap.range C.toLinearMap).topologicalClosure := by simp [ht]
  have eq : (fun ψ => L (A k (J ψ))) = ⇑C := by
    funext ψ
    rw [← op_apply]
    rfl
  rw [eq]
  exact hm

private lemma reflectP (x : E 3) (i : Fin 3) (φ : E 3 → ℂ) (hc : ContDiff ℝ ∞ φ) :
    P i (fun y => φ (x-y)) = fun y => -P i φ (x-y) := by
  funext y
  have hd := ((hc.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)
  unfold P
  rw [show fderiv ℝ (fun z => φ (x-z)) y = _ from hd.fderiv]
  simp

private lemma testKernel (k : ℂ) (φ : S) (hs : HasCompactSupport ⇑φ) (x : E 3) :
    greenIntegral volume k (L (A k φ)) x = φ x := by
  have hc : ContDiff ℝ ∞ (fun z => φ (x-z)) :=
    (φ.smooth ⊤).comp (contDiff_const.sub contDiff_id)
  have ht : HasCompactSupport (fun z => φ (x-z)) :=
    hs.comp_isClosedEmbedding (Homeomorph.subLeft x).isClosedEmbedding
  have hd (i : Fin 3) (z : E 3) :
      D i (D i (fun t => φ (x-t))) z = D i (D i φ) (x-z) := by
    rw [twice _ _ hc, twice _ _ (φ.smooth ⊤), reflectP x i φ (φ.smooth ⊤)]
    have hn : P i (fun y => -P i φ (x-y)) = -P i (fun y => P i φ (x-y)) := by
      funext y
      simp [P, fderiv_fun_neg]
    rw [hn, Pi.neg_apply, reflectP x i (P i φ) (P_reg i (φ.smooth ⊤)),neg_neg]
  have h := fundamentalSolution k _ hc ht
  simp only [hd,sub_zero] at h
  unfold greenIntegral
  calc
    _ = ∫ y, greenKernel k (x-y) * A k φ y := by
      apply integral_congr_ae
      filter_upwards [(A k φ).coeFn_toLp 2 volume] with y hy
      exact congrArg (greenKernel k (x-y) * ·) hy
    _ = _ := by
      rw [← integral_sub_left_eq_self _ volume x]
      simp only [sub_sub_self,A_apply]
      exact h

private lemma evalContinuous (k : ℂ) (hk : 0 < k.im) (x : E 3) :
    Continuous (fun f : spaceL2 => greenIntegral volume k f x) := by
  have h : MemLp (fun y => greenKernel k (x-y)) 2 volume :=
    (greenL2 k hk).comp_measurePreserving (volume.measurePreserving_sub_left x)
  let g := h.toLp _
  have he : (fun f : spaceL2 => greenIntegral volume k f x) =
      fun f => inner ℂ (star g) f := by
    funext f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star g,h.coeFn_toLp] with y hy hz
    change greenKernel k (x-y) * f y = inner ℂ (star g y) (f y)
    change g y = _ at hz
    simp [hy,hz,mul_comm]
  rw [he]
  exact continuous_const.inner continuous_id

private lemma kernel (k : ℂ) (hk : 0 < k.im) (B : spaceL2 →L[ℂ] spaceL2)
    (hB : ∀ f u, weakEq k f u ↔ B f = u) : hasGreenKernel k B := by
  intro f
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp (dense k B hB f)
  have he (n : ℕ) : ∀ᵐ x, B (g n) x = greenIntegral volume k (g n) x := by
    obtain ⟨ψ,hψ⟩ := hg n
    rw [← hψ]
    change ∀ᵐ x, B (L (A k (J ψ))) x = greenIntegral volume k (L (A k (J ψ))) x
    rw [(hB _ _).mp (weakA k (J ψ))]
    filter_upwards [(J ψ).coeFn_toLp 2 volume] with x hx
    rw [testKernel k (J ψ) ψ.hasCompactSupport]
    exact hx
  obtain ⟨ns,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp
    (B.continuous.continuousAt.tendsto.comp ht)).exists_seq_tendsto_ae
  filter_upwards [ha,ae_all_iff.mpr he] with x hx hxe
  have h : MemLp (fun y => greenKernel k (x-y)) 2 volume :=
    (greenL2 k hk).comp_measurePreserving (volume.measurePreserving_sub_left x)
  refine ⟨h.integrable_mul (Lp.memLp f), tendsto_nhds_unique hx ?_⟩
  exact (((evalContinuous k hk x).continuousAt.tendsto.comp ht).comp
    hm.tendsto_atTop).congr (fun n => (hxe (ns n)).symm)

theorem freeInverse : Expected.freeInverse := by
  intro k hk
  obtain ⟨B,hB⟩ := solve k hk
  refine ⟨B, ⟨hk, fun f u => ?_⟩, kernel k hk B hB⟩
  rw [← hB]
  have eq (φ : S) : (fun x => (∑ j : Fin 3, D j (D j φ) x) +
      ((0 : E 3 → ℂ) x - k^2) * φ x) = ⇑(A k φ) := by
    funext x
    simp [A_apply,sub_eq_add_neg]
  constructor
  · intro h φ
    rw [reg,reg,← eq]
    exact h.2 φ
  · intro h
    refine ⟨domain k f u h, fun φ => ?_⟩
    rw [eq,← reg,← reg]
    exact h φ

end JointExpansions.AN19.FreeInverse
