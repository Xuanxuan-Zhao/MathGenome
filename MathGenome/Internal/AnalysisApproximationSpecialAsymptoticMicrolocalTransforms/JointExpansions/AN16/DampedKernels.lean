import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.DampedKernels
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology
namespace JointExpansions.AN16.DampedKernels
open Complex (I)
private lemma fubiniFormula (m K : ℝ → ℝ)
    (hk : ∀ v : ℝ, (2 * (π : ℂ))⁻¹ *
      (∫ ξ : ℝ, Complex.exp (I * ↑(v * ξ)) * (m ξ : ℂ)) = ↑(K v))
    (h0 : K 0 ≠ 0) (g : ℝ → ℂ) (hg : Integrable g) (u : ℝ) :
    Integrable (fun ξ : ℝ => Complex.exp (I * ↑(u * ξ)) * (m ξ : ℂ) * lineFourier g ξ) ∧
    Integrable (fun v : ℝ => (K v : ℂ) * g (u - v)) ∧
    (2 * (π : ℂ))⁻¹ * (∫ ξ : ℝ, Complex.exp (I * ↑(u * ξ)) * (m ξ : ℂ) * lineFourier g ξ)
      = ∫ v : ℝ, (K v : ℂ) * g (u - v) := by
  have hi : Integrable (fun ξ => (m ξ : ℂ)) := by
    by_contra h
    have := hk 0
    simp [integral_undef h] at this
    exact h0 (Complex.ofReal_eq_zero.mp this.symm)
  let F := fun ξ x : ℝ => Complex.exp (I * ↑((u - x) * ξ)) * (m ξ : ℂ) * g x
  have hf : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hi.mul_prod hg).mono ?_ ?_
    · have hc : Continuous (fun p : ℝ × ℝ => Complex.exp (I * ↑((u - p.2) * p.1))) := by
        fun_prop
      simp only [F, mul_assoc]
      exact hc.aestronglyMeasurable.mul (hi.mul_prod hg).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by simp only [Function.uncurry, F, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]
  have left : (fun ξ : ℝ => Complex.exp (I * ↑(u * ξ)) * (m ξ : ℂ) * lineFourier g ξ)
      = fun ξ => ∫ x, F ξ x := by
    funext ξ
    rw [lineFourier, ← integral_const_mul]
    congr 1
    funext x
    dsimp [F]
    rw [show I * (↑((u-x)*ξ) : ℂ) = I * ↑(u*ξ) + -I * ↑(x*ξ) by push_cast; ring,
      Complex.exp_add]
    ring
  let H := fun x : ℝ => (K (u-x) : ℂ) * g x
  have right : (fun x => (2 * (π : ℂ))⁻¹ * ∫ ξ, F ξ x) = H := by
    funext x
    dsimp [F, H]
    rw [integral_mul_const, ← mul_assoc, hk]
  have hH : Integrable H := right ▸ hf.integral_prod_right.const_mul (2 * (π : ℂ))⁻¹
  rw [left]
  refine ⟨hf.integral_prod_left, ?_, ?_⟩
  · simpa [H] using hH.comp_sub_left u
  · rw [integral_integral_swap hf, ← integral_const_mul, right,
      ← integral_sub_left_eq_self H volume u]
    simp [H]

private lemma integrable_of_mass {f : ℝ → ℝ} (h : (∫ x, f x) = 1) : Integrable f := by
  by_contra hn
  simp [integral_undef hn] at h

private lemma scaled (K : ℝ → ℝ → ℝ) (f s : ℝ → ℝ)
    (mass : (∫ x, f x) = 1) (hs : ∀ ε, 0 < ε → 0 < s ε)
    (ht : Tendsto s (𝓝[>] 0) (𝓝 0))
    (scale : ∀ ε, 0 < ε → ∀ x, K ε x = f (x / s ε) / s ε)
    (pos : ∀ ε, 0 < ε → ∀ x, 0 ≤ K ε x)
    (even : ∀ ε, 0 < ε → ∀ x, K ε (-x) = K ε x)
    (mono : ∀ ε, 0 < ε → AntitoneOn (K ε) (Ici 0)) : KernelProperties K := by
  have km (ε : ℝ) (he : 0 < ε) : (∫ x, K ε x) = 1 := by
    simp_rw [scale ε he]
    rw [integral_div, Measure.integral_comp_div, abs_of_pos (hs ε he), mass, smul_eq_mul,
      mul_one, div_self (hs ε he).ne']
  have tail (d : ℝ) (hd : 0 < d) :
      Tendsto (fun ε => ∫ x in {x : ℝ | d ≤ |x|}, K ε x) (𝓝[>] 0) (𝓝 0) := by
    let S := fun ε => {x : ℝ | d ≤ |s ε * x|}
    have meas (ε) : MeasurableSet (S ε) :=
      measurableSet_le measurable_const (by fun_prop)
    have hi := integrable_of_mass mass
    have lim : Tendsto (fun ε => ∫ x, (S ε).indicator f x) (𝓝[>] 0) (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
        (Eventually.of_forall fun ε => hi.aestronglyMeasurable.indicator (meas ε)) ?_ hi.norm ?_
      · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
          by_cases hx : x ∈ S ε <;> simp [hx]
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        have hl : Tendsto (fun ε => |s ε * x|) (𝓝[>] 0) (𝓝 0) := by
          simpa using (ht.mul_const x).abs
        filter_upwards [hl.eventually (gt_mem_nhds hd)] with ε h
        exact (indicator_of_notMem (show x ∉ S ε from not_le.mpr h) f).symm
    rw [integral_zero] at lim
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    have hp := hs ε he
    have ms : MeasurableSet {x : ℝ | d ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
    rw [← integral_indicator ms]
    let G := ({x : ℝ | d ≤ |x|} : Set ℝ).indicator (K ε)
    have eq : (S ε).indicator f = fun x => s ε * G (s ε * x) := by
      funext x
      by_cases h : d ≤ |s ε * x|
      · dsimp [G]
        rw [indicator_of_mem (show x ∈ S ε from h), indicator_of_mem (show s ε * x ∈ {z : ℝ | d ≤ |z|} from h), scale ε he, mul_div_cancel_left₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
      · dsimp [G]
        rw [indicator_of_notMem (show x ∉ S ε from h), indicator_of_notMem (show s ε * x ∉ {z : ℝ | d ≤ |z|} from h), mul_zero]
    rw [eq, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hp),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  refine ⟨fun ε he => ⟨pos ε he, integrable_of_mass (km ε he), km ε he, even ε he, mono ε he⟩,
    fun d hd => ⟨tail d hd, ?_⟩⟩
  have h2 : 0 < d/2 := by positivity
  have hl := (tail (d/2) h2).div_const (d/2)
  rw [zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he using pos ε he d
  filter_upwards [self_mem_nhdsWithin] with ε he
  apply (le_div_iff₀ h2).mpr
  have hi := integrable_of_mass (km ε he)
  calc
    _ = ∫ _x in Icc (d/2) d, K ε d := by
      rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      ring
    _ ≤ ∫ x in Icc (d/2) d, K ε x := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc
      intro x hx
      exact mono ε he (h2.le.trans hx.1) hd.le hx.2
    _ ≤ _ := setIntegral_mono_set hi.integrableOn (Eventually.of_forall (pos ε he))
      (Eventually.of_forall fun x hx => hx.1.trans (le_abs_self x))

private lemma abelProps : KernelProperties abelKernel := by
  refine scaled abelKernel (fun x => (1 + x^2)⁻¹ / π) id ?_ (fun _ h => h)
    nhdsWithin_le_nhds ?_ ?_ ?_ ?_
  · rw [integral_div, integral_univ_inv_one_add_sq, div_self pi_pos.ne']
  · intro ε he x
    simp only [id, abelKernel]
    field_simp
  · intro ε he x
    unfold abelKernel
    positivity
  · intro ε he x
    simp [abelKernel]
  · intro ε he x hx y hy h
    exact div_le_div_of_nonneg_left he.le (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_right (pow_le_pow_left₀ hx h 2) _) pi_pos.le)

private lemma gaussProps : KernelProperties gaussianKernel := by
  refine scaled gaussianKernel (fun x => exp (-1 * x^2) / √π) (fun ε => √(4*ε)) ?_
    (fun ε he => by positivity) ?_ ?_ ?_ ?_ ?_
  · rw [integral_div, integral_gaussian, div_one, div_self (by positivity)]
  · exact (show Continuous (fun ε : ℝ => √(4*ε)) by fun_prop).continuousWithinAt.tendsto.trans
      (by simp)
  · intro ε he x
    unfold gaussianKernel
    rw [div_pow, Real.sq_sqrt (by positivity), div_div,
      show 4 * π * ε = π * (4 * ε) by ring, Real.sqrt_mul pi_pos.le]
    ring_nf
  · intro ε he x
    unfold gaussianKernel
    positivity
  · intro ε he x
    simp [gaussianKernel]
  · intro ε he x hx y hy h
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hx h 2)) (by positivity)))
      (by positivity)

private lemma abelEval (ε : ℝ) (he : 0 < ε) (v : ℝ) :
    (2 * (π : ℂ))⁻¹ * (∫ ξ : ℝ, Complex.exp (I * ↑(v * ξ)) * (exp (-ε * |ξ|) : ℂ))
      = ↑(abelKernel ε v) := by
  let a : ℂ := ε + I * v
  let b : ℂ := -↑ε + I * v
  have ha : 0 < a.re := by simp [a, he]
  have hb : b.re < 0 := by simp [b, he]
  let F := fun ξ : ℝ => Complex.exp (I * ↑(v * ξ)) * (exp (-ε * |ξ|) : ℂ)
  have left : EqOn F (fun x : ℝ => Complex.exp (a * x)) (Iic 0) := by
    intro x hx
    dsimp [F, a]
    rw [abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have right : EqOn F (fun x : ℝ => Complex.exp (b * x)) (Ioi 0) := by
    intro x hx
    dsimp [F, b]
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hi : Integrable F := by
    rw [← integrableOn_univ, ← (show Iic (0 : ℝ) ∪ Ioi 0 = univ from Iic_union_Ioi), integrableOn_union]
    exact ⟨(integrableOn_exp_mul_complex_Iic ha 0).congr_fun left.symm measurableSet_Iic,
      (integrableOn_exp_mul_complex_Ioi hb 0).congr_fun right.symm measurableSet_Ioi⟩
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic left, setIntegral_congr_fun measurableSet_Ioi right,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hb]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hd : (ε : ℂ)^2 + (v : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show ε^2 + v^2 ≠ 0 by positivity)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, abelKernel]
  push_cast
  field_simp
  dsimp [a,b]
  ring_nf
  simp [Complex.I_sq]

private lemma gaussEval (ε : ℝ) (he : 0 < ε) (v : ℝ) :
    (2 * (π : ℂ))⁻¹ * (∫ ξ : ℝ, Complex.exp (I * ↑(v * ξ)) * (exp (-ε * ξ^2) : ℂ))
      = ↑(gaussianKernel ε v) := by
  have h : (-(ε : ℂ)).re < 0 := by simp [he]
  have eq (ξ : ℝ) : Complex.exp (I * ↑(v * ξ)) * (exp (-ε * ξ^2) : ℂ) =
      Complex.exp (-(ε : ℂ) * (ξ : ℂ)^2 + I * v * ξ + 0) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [eq]
  rw [integral_cexp_quadratic h (I * v) 0, neg_neg]
  have pow : ((π : ℂ) / ε) ^ (1 / 2 : ℂ) = ↑(√(π / ε)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have arg : (0 : ℂ) - (I * v)^2 / (4 * -↑ε) = Complex.ofReal (-v^2 / (4 * ε)) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have coef : (2 * π)⁻¹ * √(π / ε) = (√(4 * π * ε))⁻¹ := by
    have prod : √(π / ε) * √(4 * π * ε) = 2 * π := by
      rw [← Real.sqrt_mul (by positivity),
        show π / ε * (4 * π * ε) = (2 * π)^2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [← prod, mul_inv, mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
  rw [pow, arg, ← mul_assoc, gaussianKernel, ← Complex.ofReal_exp,
    Complex.ofReal_div (exp _) _, div_eq_mul_inv (↑(exp _) : ℂ), mul_comm (↑(exp _) : ℂ)]
  congr 1
  exact_mod_cast coef

theorem abelDamping : Expected.abelDamping := by
  refine ⟨abelProps, ?_⟩
  intro g hg ε he u
  exact fubiniFormula (fun ξ => exp (-ε * |ξ|)) (abelKernel ε) (abelEval ε he)
    (by unfold abelKernel; positivity) g hg u

theorem gaussianDamping : Expected.gaussianDamping := by
  refine ⟨gaussProps, ?_⟩
  intro g hg ε he u
  exact fubiniFormula (fun ξ => exp (-ε * ξ^2)) (gaussianKernel ε) (gaussEval ε he)
    (by unfold gaussianKernel; positivity) g hg u

end JointExpansions.AN16.DampedKernels
