import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.IntegralDecay
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CombinationPhase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter Set MeasureTheory
open scoped Topology BigOperators Interval Polynomial

namespace ComplexShiftLimits

private noncomputable def phaseDerivative {K : ℕ} (L : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (K + 1), (-1 : ℝ)^i.val * L i * (x⁻¹)^(i.val + 1)

private theorem hasDerivAt_combinationPhase {K : ℕ} (L : Fin (K + 1) → ℝ)
    {x : ℝ} (hx : x ≠ 0) : HasDerivAt (combinationPhase K L) (phaseDerivative L x) x := by
  have hp (j : Fin K) :
      HasDerivAt
        (fun y : ℝ => (-1 : ℝ)^j.val * L j.succ / ((j.val + 1 : ℕ) * y^(j.val+1)))
        ((-1 : ℝ)^j.succ.val * L j.succ * (x⁻¹)^(j.succ.val+1)) x := by
    have hj : (↑(j.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have H := (((hasDerivAt_inv hx).pow (j.val + 1)).const_mul
      ((-1 : ℝ)^j.val * L j.succ / (↑(j.val + 1 : ℕ) : ℝ)))
    convert H using 1
    · funext y
      simp [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    · simp only [Fin.val_succ, Nat.add_sub_cancel, pow_succ, mul_inv_rev]
      field_simp
  have H := ((Real.hasDerivAt_log hx).const_mul (L 0)).add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hp j)
  convert H using 1
  · rfl
  · simp [phaseDerivative, Fin.sum_univ_succ]

private theorem continuousOn_phaseDerivative {K : ℕ} (L : Fin (K + 1) → ℝ) :
    ContinuousOn (phaseDerivative L) (Ioi 0) := by
  unfold phaseDerivative
  exact continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((continuousOn_id.inv₀ fun _ hx => ne_of_gt hx).pow _)

private theorem phaseDerivative_smul {K : ℕ} (L : Fin (K + 1) → ℝ) (r x : ℝ) :
    phaseDerivative (r • L) x = r * phaseDerivative L x := by
  simp only [phaseDerivative, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem continuous_phaseDerivative_coeff {K : ℕ} (x : ℝ) :
    Continuous (fun L : Fin (K + 1) → ℝ => phaseDerivative L x) := by
  unfold phaseDerivative
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (continuous_apply i)).mul continuous_const

private theorem ae_phaseDerivative_ne_zero {K : ℕ} {L : Fin (K + 1) → ℝ} (hL : L ≠ 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), phaseDerivative L x ≠ 0 := by
  let P : ℝ[X] := ∑ i : Fin (K + 1), Polynomial.monomial i.val ((-1 : ℝ)^i.val * L i)
  have hcoeff (i : Fin (K + 1)) : P.coeff i.val = (-1 : ℝ)^i.val * L i := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right (fun he => hj (Fin.ext he))]
    · simp
  have hP : P ≠ 0 := by
    intro hzero
    apply hL
    ext i
    have h := hcoeff i
    rw [hzero, Polynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have heval (x : ℝ) : phaseDerivative L x = x⁻¹ * P.eval x⁻¹ := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, phaseDerivative,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have hf := (Polynomial.finite_setOfPred_isRoot hP).preimage (Equiv.inv ℝ).injective.injOn
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (fun y : ℝ => y⁻¹) ⁻¹' {t | P.IsRoot t} :=
    ae_iff.mpr (by simpa using hf.measure_zero (μ := (volume : Measure ℝ)))
  have hzero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hnull, hzero] with x hroot hx
  rw [heval]
  exact mul_ne_zero (inv_ne_zero hx) (by exact hroot)

private noncomputable def phaseExp {K : ℕ} (L : Fin (K + 1) → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (combinationPhase K L x : ℂ))

private theorem norm_phaseExp {K : ℕ} (L : Fin (K + 1) → ℝ) (x : ℝ) :
    ‖phaseExp L x‖ = 1 := by
  rw [phaseExp, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem measurable_phaseExp {K : ℕ} (L : Fin (K + 1) → ℝ) :
    Measurable (phaseExp L) := by
  unfold phaseExp combinationPhase Specs.combinationPhaseValue
  fun_prop

private theorem hasDerivAt_phaseExp {K : ℕ} (L : Fin (K + 1) → ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phaseExp L) (Complex.I * (phaseDerivative L x : ℂ) * phaseExp L x) x := by
  have h := ((hasDerivAt_combinationPhase L hx).ofReal_comp).const_mul Complex.I
  simpa [phaseExp, mul_comm] using! h.cexp

private theorem intervalIntegrable_phaseExp {K : ℕ} (L : Fin (K + 1) → ℝ) (a b : ℝ) :
    IntervalIntegrable (phaseExp L) volume a b := by
  apply IntervalIntegrable.mono_fun (f := fun _ => (1 : ℝ)) intervalIntegrable_const
    (measurable_phaseExp L).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [norm_phaseExp]

private theorem contDiffOn_phaseDerivative {K : ℕ} (L : Fin (K + 1) → ℝ) :
    ContDiffOn ℝ 1 (phaseDerivative L) (Ioi 0) := by
  unfold phaseDerivative
  exact ContDiffOn.sum fun i _ =>
    contDiffOn_const.mul ((contDiffOn_id.inv fun _ hx => ne_of_gt hx).pow _)

private theorem norm_integral_mul_phaseExp_le {K : ℕ} (L : Fin (K + 1) → ℝ)
    {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) :
    ‖∫ x in a..b, (w x : ℂ) * phaseExp L x‖ ≤ ∫ x in a..b, |w x| := by
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  simp only [norm_mul, norm_phaseExp, mul_one, Complex.norm_real, Real.norm_eq_abs, le_refl]

/-- A fixed test function times the normalized derivative has an integral of
order the reciprocal of the phase scale. -/
private theorem weighted_phase_bound {K : ℕ} {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Ioi 0)) :
    ∃ B : ℝ, ∀ (r : ℝ), 0 < r → ∀ L : Fin (K + 1) → ℝ,
      ‖∫ x in a..1, ((w x * phaseDerivative L x : ℝ) : ℂ) * phaseExp (r • L) x‖ ≤ B / r := by
  have hpos : [[a, (1 : ℝ)]] ⊆ Ioi 0 := by
    rw [uIcc_of_le ha₁]
    exact fun _ hx => ha.trans_le hx.1
  have hd := (hw.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hpos
  refine ⟨|w 1| + |w a| + ∫ x in a..1, |deriv w x|, ?_⟩
  intro r hr L
  let E := phaseExp (r • L)
  let F (x : ℝ) : ℂ := ((w x * phaseDerivative L x : ℝ) : ℂ) * E x
  let c : ℂ := Complex.I * (r : ℂ)
  let V (x : ℝ) : ℂ := c * (phaseDerivative L x : ℂ) * E x
  have hE (x) (hx : x ∈ [[a, (1 : ℝ)]]) : HasDerivAt E (V x) x := by
    simpa only [E, V, c, phaseDerivative_smul, Complex.ofReal_mul, mul_assoc]
      using hasDerivAt_phaseExp (r • L) (ne_of_gt (hpos hx))
  have hEc : ContinuousOn E [[a, (1 : ℝ)]] :=
    fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hW (x) (hx : x ∈ [[a, (1 : ℝ)]]) :
      HasDerivAt (fun t => (w t : ℂ)) ((deriv w x : ℝ) : ℂ) x := by
    have h := (hw.differentiableOn one_ne_zero x (hpos hx)).differentiableAt
      (isOpen_Ioi.mem_nhds (hpos hx))
    exact h.hasDerivAt.ofReal_comp
  have hiD : IntervalIntegrable (fun x => ((deriv w x : ℝ) : ℂ)) volume a 1 :=
    (Complex.continuous_ofReal.continuousOn.comp hd (mapsTo_univ _ _)).intervalIntegrable
  have hiV : IntervalIntegrable V volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_const.mul
      (Complex.continuous_ofReal.continuousOn.comp ((continuousOn_phaseDerivative L).mono hpos)
        (mapsTo_univ _ _))).mul hEc
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hW hE hiD hiV
  have hfactor : (fun x => (w x : ℂ) * V x) = fun x => c * F x := by
    funext x
    simp only [V, F, Complex.ofReal_mul]
    ring
  change (∫ x in a..1, (w x : ℂ) * V x) = _ at hIBP
  rw [hfactor, intervalIntegral.integral_const_mul] at hIBP
  apply (le_div_iff₀ hr).2
  calc
    ‖∫ x in a..1, F x‖ * r = ‖c * ∫ x in a..1, F x‖ := by
      rw [norm_mul, show ‖c‖ = r by simp [c, abs_of_pos hr], mul_comm]
    _ = ‖(w 1 : ℂ) * E 1 - (w a : ℂ) * E a - ∫ x in a..1, ((deriv w x : ℝ) : ℂ) * E x‖ :=
      congrArg norm hIBP
    _ ≤ ‖(w 1 : ℂ) * E 1‖ + ‖(w a : ℂ) * E a‖ +
        ‖∫ x in a..1, ((deriv w x : ℝ) : ℂ) * E x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_mul, E, norm_phaseExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl (norm_integral_mul_phaseExp_le (r • L) ha₁ (deriv w))

/-- Regularize the reciprocal of the limiting derivative. The loss in the
unweighted integral is bounded by an integral that vanishes as the
regularization parameter decreases to zero. -/
private theorem exists_phase_weight {K : ℕ} {L : Fin (K + 1) → ℝ} (hL : L ≠ 0)
    {a ε : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hε : 0 < ε) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 1 w (Ioi 0) ∧
      (∫ x in a..1, |1 - w x * phaseDerivative L x|) < ε := by
  let d := phaseDerivative L
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let w (n : ℕ) (x : ℝ) := d x / (d x ^ 2 + δ n)
  let err (n : ℕ) (x : ℝ) := δ n / (d x ^ 2 + δ n)
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hn (n : ℕ) (x : ℝ) : 0 < d x ^ 2 + δ n := add_pos_of_nonneg_of_pos (sq_nonneg _) (hp _)
  have hd : ContDiffOn ℝ 1 d (Ioi 0) := contDiffOn_phaseDerivative L
  have heq (n : ℕ) (x : ℝ) : |1 - w n x * d x| = err n x := by
    have H : 1 - w n x * d x = err n x := by
      dsimp only [w, err]
      field_simp [ne_of_gt (hn n x)]
      ring
    rw [H, abs_of_nonneg (div_nonneg (hp n).le (hn n x).le)]
  have hs : [[a, (1 : ℝ)]] ⊆ Ioi 0 := by
    rw [uIcc_of_le ha₁]
    exact fun _ hx => ha.trans_le hx.1
  have hlim : Tendsto (fun n => ∫ x in a..1, err n x) atTop (𝓝 0) := by
    rw [← show (∫ x in a..1, (0 : ℝ)) = 0 by simp]
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n =>
        (show ContinuousOn (err n) [[a, 1]] from
          (continuousOn_const.div ((hd.continuousOn.pow 2).add continuousOn_const)
            (fun x _ => ne_of_gt (hn n x))).mono hs).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hp n).le (hn n x).le)]
        exact (div_le_one (hn n x)).2 (le_add_of_nonneg_left (sq_nonneg (d x)))
    · exact intervalIntegrable_const
    · filter_upwards [ae_phaseDerivative_ne_zero hL] with x hx _
      have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [err, Pi.div_def] using hδ.div (tendsto_const_nhds.add hδ) (by simpa using pow_ne_zero 2 hx)
  obtain ⟨n, hnε⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  refine ⟨w n, hd.div ((hd.pow 2).add contDiffOn_const) (fun x _ => ne_of_gt (hn n x)), ?_⟩
  change (∫ x in a..1, |1 - w n x * d x|) < ε
  simpa only [heq] using hnε

private theorem phaseExp_truncated_decay {K : ℕ} {r : ℕ → ℝ} {U : ℕ → Fin (K + 1) → ℝ}
    {L : Fin (K + 1) → ℝ} (hr : Tendsto r atTop atTop)
    (hU : Tendsto U atTop (𝓝 L)) (hU₁ : ∀ n, ‖U n‖ ≤ 1) (hL : L ≠ 0)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    Tendsto (fun n => ∫ x in a..1, phaseExp (r n • U n) x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun y hy => Eventually.of_forall fun _ => hy.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨w, hw, herr⟩ := exists_phase_weight hL ha ha₁ (half_pos hε)
  obtain ⟨B, hB⟩ := weighted_phase_bound (K := K) ha ha₁ hw
  let R (n : ℕ) (x : ℝ) := 1 - w x * phaseDerivative (U n) x
  let R₀ (x : ℝ) := 1 - w x * phaseDerivative L x
  let E (n : ℕ) := phaseExp (r n • U n)
  have hs : [[a, (1 : ℝ)]] ⊆ Ioi 0 := by
    rw [uIcc_of_le ha₁]
    exact fun _ hx => ha.trans_le hx.1
  have hEc (n : ℕ) : ContinuousOn (E n) [[a, 1]] := fun x hx =>
    (hasDerivAt_phaseExp _ (ne_of_gt (hs hx))).continuousAt.continuousWithinAt
  have hRc (n : ℕ) : ContinuousOn (R n) [[a, 1]] :=
    continuousOn_const.sub ((hw.continuousOn.mono hs).mul ((continuousOn_phaseDerivative _).mono hs))
  let bound (x : ℝ) := 1 + |w x| * ∑ i : Fin (K + 1), |(x⁻¹)^(i.val + 1)|
  have hbound : ContinuousOn bound [[a, 1]] :=
    continuousOn_const.add <| (hw.continuousOn.mono hs).abs.mul <|
      continuousOn_finsetSum _ fun i _ =>
        ((continuousOn_id.inv₀ fun _ hx => ne_of_gt (hs hx)).pow _).abs
  have hle (n : ℕ) (x : ℝ) : |R n x| ≤ bound x := by
    have hD : |phaseDerivative (U n) x| ≤ ∑ i : Fin (K + 1), |(x⁻¹)^(i.val + 1)| := by
      unfold phaseDerivative
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
        ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (U n) i).trans (hU₁ n))
    calc
      |R n x| ≤ 1 + |w x * phaseDerivative (U n) x| := by
        simpa [R] using abs_sub_le (1 : ℝ) 0 (w x * phaseDerivative (U n) x)
      _ ≤ bound x := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
  have hlim : Tendsto (fun n => ∫ x in a..1, |R n x|) atTop (𝓝 (∫ x in a..1, |R₀ x|)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
    · exact Eventually.of_forall fun n => (hRc n).abs.intervalIntegrable.aestronglyMeasurable_restrict_uIoc
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x _ => by
        simpa using hle n x
    · exact hbound.intervalIntegrable
    · exact Eventually.of_forall fun x _ =>
        (tendsto_const_nhds.sub (((continuous_phaseDerivative_coeff x).continuousAt.tendsto.comp
          hU).const_mul (w x))).abs
  have hsmall : ∀ᶠ n in atTop, B / r n < ε / 2 :=
    (tendsto_order.mp (tendsto_const_nhds.div_atTop hr)).2 _ (half_pos hε)
  filter_upwards [(tendsto_order.mp hlim).2 (ε / 2) herr, hsmall,
    (tendsto_atTop.1 hr 1).mono fun _ hn => zero_lt_one.trans_le hn] with n hn hsmall hrn
  let F (x : ℝ) : ℂ := ((w x * phaseDerivative (U n) x : ℝ) : ℂ) * E n x
  let G (x : ℝ) : ℂ := (R n x : ℂ) * E n x
  have hsplit : (∫ x in a..1, E n x) = (∫ x in a..1, F x) + ∫ x in a..1, G x := by
    have hF : ContinuousOn F [[a, 1]] :=
      (Complex.continuous_ofReal.continuousOn.comp
        ((hw.continuousOn.mono hs).mul ((continuousOn_phaseDerivative _).mono hs))
        (mapsTo_univ _ _)).mul (hEc n)
    have hG : ContinuousOn G [[a, 1]] :=
      (Complex.continuous_ofReal.continuousOn.comp (hRc n) (mapsTo_univ _ _)).mul (hEc n)
    rw [← intervalIntegral.integral_add hF.intervalIntegrable hG.intervalIntegrable]
    congr 1
    funext x
    simp only [F, G, R, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  have h₁ := (hB (r n) hrn (U n)).trans_lt hsmall
  have h₂ := (norm_integral_mul_phaseExp_le (r n • U n) ha₁ (R n)).trans_lt hn
  exact (add_lt_add h₁ h₂).trans_eq (add_halves ε)

/-- The common logarithmic and inverse-power phase integral decays as the
supremum norm of its coefficient vector tends to infinity. -/
theorem combinationIntegral_decay (K : ℕ) :
    Tendsto (combinationIntegral K) (Bornology.cobounded (Fin (K + 1) → ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  by_contra! h
  obtain ⟨ε, hε, hbad⟩ := h
  rw [Filter.hasBasis_cobounded_norm.frequently_iff] at hbad
  have hseq (n : ℕ) : ∃ L : Fin (K + 1) → ℝ,
      (n : ℝ) + 1 ≤ ‖L‖ ∧ ε ≤ ‖combinationIntegral K L‖ := by
    obtain ⟨L, hL, hI⟩ := hbad ((n : ℝ) + 1) trivial
    exact ⟨L, hL, by simpa [dist_zero_right] using hI⟩
  choose W hW hI using hseq
  let r (n : ℕ) := ‖W n‖
  let U (n : ℕ) := (r n)⁻¹ • W n
  have hr₀ (n : ℕ) : 0 < r n := lt_of_lt_of_le (by positivity) (hW n)
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun n => (le_add_of_nonneg_right zero_le_one).trans (hW n)) tendsto_natCast_atTop_atTop
  have hU (n : ℕ) : ‖U n‖ = 1 := by
    change ‖(r n)⁻¹ • W n‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr₀ n))]
    exact inv_mul_cancel₀ (ne_of_gt (hr₀ n))
  have hrecover (n : ℕ) : r n • U n = W n := by
    change r n • ((r n)⁻¹ • W n) = W n
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hr₀ n)), one_smul]
  obtain ⟨L, hL, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin (K + 1) → ℝ) 1).tendsto_subseq
    (x := U) (fun n => by simpa [Metric.mem_sphere, dist_zero_right] using hU n)
  have hLne : L ≠ 0 := by
    intro hzero
    simp [hzero] at hL
  let a : ℝ := min (ε / 2) (1 / 2)
  have ha : 0 < a := lt_min (half_pos hε) (by norm_num)
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have haε : a ≤ ε / 2 := min_le_left _ _
  have ht := phaseExp_truncated_decay (hr.comp hφ.tendsto_atTop) hlim
    (fun n => (hU (φ n)).le) hLne ha ha₁
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp ht) _ (half_pos hε)).exists
  have htail : ‖∫ x in a..1, phaseExp (W (φ n)) x‖ < ε / 2 := by
    simpa [Function.comp_def, hrecover, dist_zero_right] using hn
  have hhead : ‖∫ x in (0 : ℝ)..a, phaseExp (W (φ n)) x‖ ≤ a := by
    simpa [abs_of_pos ha] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := 0) (b := a)
        (f := phaseExp (W (φ n))) (fun x _ => (norm_phaseExp _ x).le))
  have heq : combinationIntegral K (W (φ n)) =
      (∫ x in (0 : ℝ)..a, phaseExp (W (φ n)) x) + ∫ x in a..1, phaseExp (W (φ n)) x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_phaseExp _ _ _) (intervalIntegrable_phaseExp _ _ _)).symm
  have hlt := (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt (hhead.trans haε) htail)
  rw [add_halves, ← heq] at hlt
  exact (not_lt_of_ge (hI (φ n))) hlt

end ComplexShiftLimits
