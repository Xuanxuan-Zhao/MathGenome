import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SignInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Filter Complex Set
open scoped Topology
open JointExpansions.AN19
namespace JointExpansions.AN16.SignInverse

private def wave (ε t y : ℝ) : ℂ :=
  exp (I * ↑(y * t)) * ((Real.exp (-ε * |y|) : ℂ) *
    (if 0 < y then 1 else if y < 0 then -1 else 0))

private lemma halves {ε : ℝ} (h : 0 < ε) (t : ℝ) :
    Integrable (wave ε t) ∧ (∫ y, wave ε t y) =
      -(1 / (ε + I * t)) + -1 / (-↑ε + I * t) := by
  have hp : 0 < ((ε : ℂ) + I * t).re := by simpa
  have hn : (- (ε : ℂ) + I * t).re < 0 := by simpa
  have a : EqOn (wave ε t) (fun y : ℝ => -exp ((ε + I * t) * y)) (Iio 0) := by
    intro y hy
    change y < 0 at hy
    simp only [wave, ite_eq_right hy.not_gt, ite_eq_left hy, abs_of_neg hy, ofReal_exp, ofReal_mul,
      ofReal_neg, mul_neg, mul_one, ← exp_add]
    congr 2; ring
  have b : EqOn (wave ε t) (fun y : ℝ => exp ((-↑ε + I * t) * y)) (Ioi 0) := by
    intro y hy
    change 0 < y at hy
    simp only [wave, ite_eq_left hy, abs_of_pos hy, ofReal_exp, ofReal_mul,
      ofReal_neg, mul_one, ← exp_add]
    congr 1; ring
  have hl : IntegrableOn (wave ε t) (Iic 0) :=
    Iff.mpr integrableOn_Iic_iff_integrableOn_Iio
      ((Iff.mp integrableOn_Iic_iff_integrableOn_Iio
        (integrableOn_exp_mul_complex_Iic hp 0).neg).congr_fun a.symm measurableSet_Iio)
  have hr := (integrableOn_exp_mul_complex_Ioi hn 0).congr_fun b.symm measurableSet_Ioi
  constructor
  · simpa [Iic_union_Ioi] using hl.union hr
  rw [← intervalIntegral.integral_Iic_add_Ioi hl hr, integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio a, setIntegral_congr_fun measurableSet_Ioi b,
    ← integral_Iic_eq_integral_Iio, integral_neg, integral_exp_mul_complex_Iic hp,
    integral_exp_mul_complex_Ioi hn]
  simp

theorem damped : Expected.damped := by
  intro ε h
  constructor
  · let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he : MeasurePreserving e :=
      (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
    have hi := (halves h 0).1
    unfold wave at hi
    simp only [mul_zero, ofReal_zero, exp_zero, one_mul] at hi
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  intro x
  unfold dampedSign signSymbol
  rw [(FourierScale.realCoordinates (fun y => (Real.exp (-ε * |y|) : ℂ) *
    (if 0 < y then 1 else if y < 0 then -1 else 0)) x).2]
  change _ * (∫ y, wave ε (x 0) y) = _
  rw [(halves h _).2]
  have hp : (ε : ℂ) + I * x 0 ≠ 0 := fun he => by
    have := congrArg Complex.re he
    simp [h.ne'] at this
  have hn : -(ε : ℂ) + I * x 0 ≠ 0 := fun he => by
    have := congrArg Complex.re he
    simp [h.ne'] at this
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : (x 0 : ℂ)^2 + (ε : ℂ)^2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, ofReal_ne_zero]
    positivity
  field_simp
  ring_nf
  simp
  ring

private def diff (φ : SchwartzTests 1) (x : E 1) : ℂ :=
  (φ x - φ (-x)) / (x 0 : ℂ)

private lemma diff_int (φ : SchwartzTests 1) : Integrable (diff φ) := by
  let C := SchwartzMap.seminorm ℂ 0 1 φ
  have hc : 0 ≤ C := apply_nonneg _ _
  have hg : Integrable ((Metric.closedBall (0 : E 1) 1).indicator (fun _ => 2*C)) :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine (hg.add (φ.integrable.sub φ.integrable.comp_neg).norm).mono' ?_ ?_
  · unfold diff
    apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards with x
  simp only [Pi.add_apply, Pi.sub_apply, diff, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hx : ‖x‖ = |x 0| := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  by_cases hs : x ∈ Metric.closedBall (0 : E 1) 1
  · rw [indicator_of_mem hs]
    apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    by_cases hz : x 0 = 0
    · simp [hz, hc]
    have hb : ∀ y ∈ (univ : Set (E 1)), ‖fderiv ℝ φ y‖ ≤ C := by
      intro y _
      simpa [norm_iteratedFDeriv_one, C] using φ.norm_iteratedFDeriv_le_seminorm ℂ 1 y
    have hh := (convex_univ : Convex ℝ (univ : Set (E 1))).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => φ.differentiable y) hb (mem_univ (-x)) (mem_univ x)
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hx, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    exact (div_le_iff₀ (abs_pos.mpr hz)).mpr (hh.trans_eq (by ring))
  · rw [indicator_of_notMem hs, zero_add]
    simp [Metric.mem_closedBall, hx] at hs
    exact div_le_self (norm_nonneg _) hs.le

private lemma reflect_limit (φ : SchwartzTests 1) (f : ℝ → E 1 → ℂ)
    (hi : ∀ ε, 0 < ε → Integrable (f ε))
    (hb : ∀ ε, 0 < ε → ∀ x, ‖f ε x + f ε (-x)‖ ≤ ‖diff φ x‖)
    (hl : ∀ x, Tendsto (fun ε => f ε x + f ε (-x)) (𝓝[>] 0) (𝓝 (diff φ x))) :
    Tendsto (fun ε => ∫ x, f ε x) (𝓝[>] 0) (𝓝 ((∫ x, diff φ x) / 2)) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun ε x => f ε x + f ε (-x)) (f := diff φ) (l := 𝓝[>] 0)
    (fun x => ‖diff φ x‖)
    (eventually_mem_nhdsWithin.mono fun ε he =>
      ((hi ε he).add (hi ε he).comp_neg).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun ε he => Eventually.of_forall (hb ε he))
    (diff_int φ).norm (Eventually.of_forall hl)
  apply (ht.div_const 2).congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε he
  rw [integral_add (hi ε he) (hi ε he).comp_neg, integral_neg_eq_self]
  ring

private lemma cut_limit (φ : SchwartzTests 1) :
    Tendsto (excision φ) (𝓝[>] 0) (𝓝 ((∫ x, diff φ x) / 2)) := by
  let f := fun (ε : ℝ) (x : E 1) => if ε < |x 0| then φ x / (x 0 : ℂ) else 0
  have eq (ε : ℝ) (x : E 1) :
      f ε x + f ε (-x) = if ε < |x 0| then diff φ x else 0 := by
    simp only [f, PiLp.neg_apply, abs_neg, ofReal_neg, diff]
    split <;> ring
  apply reflect_limit φ f
  · intro ε he
    refine (φ.integrable.norm.div_const ε).mono' ?_ ?_
    · unfold f
      apply Measurable.aestronglyMeasurable
      exact Measurable.ite (by measurability) (by fun_prop) measurable_const
    filter_upwards with x
    dsimp [f]
    split
    next h =>
      rw [norm_div, norm_real, Real.norm_eq_abs]
      exact div_le_div_of_nonneg_left (norm_nonneg _) he h.le
    next => simp; positivity
  · intro ε he x
    rw [eq]
    split <;> simp
  intro x
  simp_rw [eq]
  by_cases hx : x 0 = 0
  · simp [diff, hx]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (abs_pos.mpr hx))] with ε he
  exact (ite_eq_left (show ε < |x 0| from he)).symm

private lemma pv_eq (φ : SchwartzTests 1) : pv φ = (∫ x, diff φ x) / 2 :=
  (cut_limit φ).limUnder_eq

local notation "κ" => (I / (Real.pi : ℂ))
private lemma kn : κ ≠ 0 :=
  div_ne_zero I_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)

private def kernel (ε : ℝ) (x : E 1) : ℂ :=
  (x 0 : ℂ) / ((x 0 : ℂ)^2 + (ε : ℂ)^2)

private lemma spatial (φ : SchwartzTests 1) :
    Tendsto (fun ε => ∫ x, kernel ε x * φ x) (𝓝[>] 0) (𝓝 (pv φ)) := by
  rw [pv_eq]
  let r := fun (ε t : ℝ) => t^2 / (t^2 + ε^2)
  have eq (ε : ℝ) (x : E 1) :
      kernel ε x * φ x + kernel ε (-x) * φ (-x) = (r ε (x 0) : ℂ) * diff φ x := by
    simp only [kernel, PiLp.neg_apply, ofReal_neg, neg_sq, r, ofReal_div, ofReal_add,
      ofReal_pow, diff]
    by_cases hx : x 0 = 0
    · simp [hx]
    have hz := ofReal_ne_zero.mpr hx
    rw [div_mul_div_comm, show (x 0 : ℂ)^2 * (φ x - φ (-x)) =
      ((x 0 : ℂ) * (φ x - φ (-x))) * (x 0 : ℂ) by ring, mul_div_mul_right _ _ hz]
    ring
  apply reflect_limit φ (fun ε x => kernel ε x * φ x)
  · intro ε he
    have hi := ((TemperedTransform.l1 _ (damped ε he).1).2.2 φ).1
    apply (hi.const_mul κ⁻¹).congr
    filter_upwards with x
    rw [(damped ε he).2, mul_assoc, inv_mul_cancel_left₀ kn]
    rfl
  · intro ε he x
    rw [eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ r ε (x 0) by
      unfold r; positivity)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  intro x
  simp_rw [eq]
  by_cases hx : x 0 = 0
  · simp [hx, diff]
  have hc : ContinuousAt (fun ε => (r ε (x 0) : ℂ) * diff φ x) 0 := by
    unfold r
    have h : (x 0)^2 + (0:ℝ)^2 ≠ 0 := by simp [hx]
    fun_prop
  simpa [r, hx] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

private lemma sign_meas : Measurable signSymbol := by
  unfold signSymbol
  exact Measurable.ite (by measurability) measurable_const
    (Measurable.ite (by measurability) measurable_const measurable_const)

private lemma sign_bound (x : E 1) : ‖signSymbol x‖ ≤ 1 := by
  unfold signSymbol
  split_ifs <;> simp

private lemma spectral (ψ : SchwartzTests 1) :
    Tendsto (fun ε => ∫ x, dampedSign ε x * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, signSymbol x * ψ x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖)
  · filter_upwards with ε
    apply Measurable.aestronglyMeasurable
    exact (Measurable.mul (by fun_prop) sign_meas).mul ψ.continuous.measurable
  · filter_upwards [eventually_mem_nhdsWithin] with ε he
    change 0 < ε at he
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [dampedSign, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (sign_bound x)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (abs_nonneg _))
  · exact ψ.integrable.norm
  filter_upwards with x
  have hc : Continuous (fun ε => dampedSign ε x * ψ x) := by unfold dampedSign; fun_prop
  simpa [dampedSign] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

open P102.Specs.U3.TemperedFourier (Induces regularLp_value)

theorem pairing (φ : SchwartzTests 1) :
    (∫ x, signSymbol x * inverseFourierSchwartz 1 φ x) = κ * pv φ := by
  apply tendsto_nhds_unique (spectral (inverseFourierSchwartz 1 φ))
  apply ((spatial φ).const_mul κ).congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε he
  obtain ⟨hs, _, hi⟩ := TemperedTransform.l1 _ (damped ε he).1
  rw [← (hs (inverseFourierSchwartz 1 φ)).2]
  change _ = inverseFourierDual (regularLp_value
    (memLp_one_iff_integrable.mpr (damped ε he).1).toLp) φ
  rw [(hi φ).2, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [(damped ε he).2, mul_assoc]
  rfl

theorem identity : Expected.identity := by
  have hm : MemLp signSymbol ⊤ volume :=
    memLp_top_of_bound sign_meas.aestronglyMeasurable 1 (Eventually.of_forall sign_bound)
  let s : Tempered 1 := regularLp_value hm.toLp
  have hs : Induces s signSymbol := by
    intro φ
    refine ⟨φ.integrable.bdd_mul sign_meas.aestronglyMeasurable
      (Eventually.of_forall sign_bound), ?_⟩
    change (Lp.toTemperedDistribution hm.toLp) φ = _
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx, smul_eq_mul, mul_comm]
  refine ⟨s, κ⁻¹ • inverseFourierDual s, hs, ?_, ?_⟩
  · intro φ
    change κ⁻¹ * s (inverseFourierSchwartz 1 φ) = _
    rw [(hs _).2, pairing, inv_mul_cancel_left₀ kn]
  · rw [smul_inv_smul₀ kn]

theorem principalValue : Expected.principalValue := by
  obtain ⟨_, p, _, hp, _⟩ := identity
  constructor
  · exact (show ⇑p = pv from funext hp) ▸ p.continuous
  intro φ
  rw [pv_eq]
  exact cut_limit φ

end JointExpansions.AN16.SignInverse
