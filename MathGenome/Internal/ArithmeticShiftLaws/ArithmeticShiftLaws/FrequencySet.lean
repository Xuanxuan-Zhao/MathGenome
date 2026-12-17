import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FrequencySet
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Support

open scoped ENNReal BigOperators
open MeasureTheory Set Filter

namespace ArithmeticShiftLaws

open CoreSpec BinExperimentSpec FrequencySetSpec

noncomputable section

open private binMass_tsum binMass_mul_conditional from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment

private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem phase_sub (x y : ℝ) : phase x * star (phase y) = phase (x - y) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

private theorem weighted_summable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ι → ℝ≥0∞} (ha : (∑' i, a i) ≠ ∞) {f : ι → E} {C : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ C) : Summable (fun i => (a i).toReal • f i) := by
  apply ((ENNReal.summable_toReal ha).mul_right C).of_norm_bounded
  intro i
  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg

private theorem weighted_tsum_norm_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ι → ℝ≥0∞} (ha : (∑' i, a i) = 1) {f : ι → E}
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖∑' i, (a i).toReal • f i‖ ≤ 1 := by
  have hfin : (∑' i, a i) ≠ ∞ := ha.trans_ne ENNReal.one_ne_top
  have hs := ENNReal.summable_toReal hfin
  have hb (i : ι) : ‖(a i).toReal • f i‖ ≤ (a i).toReal := by
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    simpa using mul_le_mul_of_nonneg_left (hf i) (ENNReal.toReal_nonneg (a := a i))
  have hnorm := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    _ ≤ ∑' i, ‖(a i).toReal • f i‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, (a i).toReal := hnorm.tsum_le_tsum hb hs
    _ = 1 := by
      rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfin), ha, ENNReal.toReal_one]

/-- The cosine transform of the triangular weight, using its evenness to integrate on `[0,1]`. -/
private def triangleKernel (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, 2 * (1 - t) * Real.cos (t * x)

private theorem triangleKernel_formula {x : ℝ} (hx : x ≠ 0) :
    triangleKernel x = 2 * (1 - Real.cos x) / x ^ 2 := by
  have hd (t : ℝ) :
      HasDerivAt (fun s : ℝ => 2 * ((1-s) * Real.sin (s*x) / x - Real.cos (s*x) / x^2))
        (2 * (1-t) * Real.cos (t*x)) t := by
    have ht : HasDerivAt (fun s : ℝ => s*x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hs : HasDerivAt (fun s : ℝ => Real.sin (s*x)) (Real.cos (t*x)*x) t :=
      (Real.hasDerivAt_sin _).comp t ht
    have hc : HasDerivAt (fun s : ℝ => Real.cos (s*x)) (-Real.sin (t*x)*x) t :=
      (Real.hasDerivAt_cos _).comp t ht
    have hlin : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · norm_num
    have h := (((hlin.mul hs).div_const x).sub (hc.div_const (x^2))).const_mul 2
    convert h using 1
    field_simp
    ring
  rw [triangleKernel, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

private theorem integral_triangle_weight : (∫ t in (0 : ℝ)..1, 2 * (1-t)) = 1 := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => 2*s - s^2) (2 * (1-t)) t := by
    convert ((hasDerivAt_id t).const_mul (2 : ℝ)).sub ((hasDerivAt_id t).pow 2) using 1
    · rfl
    · simp [id]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private theorem triangleKernel_nonneg (x : ℝ) : 0 ≤ triangleKernel x := by
  by_cases hx : x = 0
  · rw [hx, triangleKernel]
    simp only [mul_zero, Real.cos_zero, mul_one, integral_triangle_weight, zero_le_one]
  · rw [triangleKernel_formula hx]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)

private theorem triangleKernel_lower {x : ℝ} (hx : |x| ≤ 1) :
    1 / 2 ≤ triangleKernel x := by
  have h : (∫ t in (0 : ℝ)..1, (1/2 : ℝ) * (2 * (1-t))) = 1 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_triangle_weight, mul_one]
  rw [← h, triangleKernel]
  apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  have ht' : |t| ≤ 1 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have htx : |t*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg t) hx).trans ht'
  have hc : (1/2 : ℝ) ≤ Real.cos (t*x) := by
    have hs := sq_le_sq.mpr (show |t*x| ≤ |(1:ℝ)| by simpa using htx)
    linarith [Real.one_sub_sq_div_two_le_cos (x := t*x)]
  rw [mul_comm (1/2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hc (by linarith [ht.2])

private theorem phaseEnergy_le_one {Q : Finset ℕ} {w : ℝ → ℝ}
    (hQ : IsPrimeSet Q) (hw : IsBinWindow w) (Y : ℕ → ℝ) (t : ℝ) :
    phaseEnergy Q w Y t ≤ 1 := by
  have hc := (binLaw Q w hQ hw).2.1
  have h (b : ℤ) : ‖conditionalPhase Q w Y t b‖ ≤ 1 :=
    weighted_tsum_norm_le (hc b) (fun m => le_of_eq (norm_phase (t * Y m)))
  have hb := binMass_tsum Q hQ hw
  have he := weighted_tsum_norm_le hb
    (f := fun b => ‖conditionalPhase Q w Y t b‖ ^ 2) (fun b => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [h b, norm_nonneg (conditionalPhase Q w Y t b)])
  exact (le_abs_self _).trans he

private def swapBin : (ℕ × ℤ × ℕ) ≃ (ℤ × ℕ × ℕ) where
  toFun q := (q.2.1, q.1, q.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem conditionalPhase_sq {Q : Finset ℕ} {w : ℝ → ℝ} {b : ℤ}
    (hc : (∑' m, binConditional Q w b m) = 1) (Y : ℕ → ℝ) (t : ℝ) :
    (‖conditionalPhase Q w Y t b‖ ^ 2 : ℝ) =
      ∑' q : ℕ × ℕ, (binConditional Q w b q.1 * binConditional Q w b q.2).toReal *
        Real.cos (t * (Y q.1 - Y q.2)) := by
  let z (m : ℕ) := (binConditional Q w b m).toReal • phase (t * Y m)
  have hz : Summable (fun m => ‖z m‖) := by
    simpa [z, norm_smul, norm_phase, Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      (ENNReal.summable_toReal (hc.trans_ne ENNReal.one_ne_top))
  have hz' : Summable (fun m => ‖star (z m)‖) := by simpa using hz
  have hs := summable_mul_of_summable_norm hz hz'
  have he := congrArg Complex.re (tsum_mul_tsum_of_summable_norm hz hz')
  rw [← tsum_star] at he
  simp only [Complex.star_def, Complex.mul_conj'] at he
  change _ = (∑' q : ℕ × ℕ, z q.1 * star (z q.2)).re at he
  rw [Complex.re_tsum hs] at he
  change (‖∑' m, z m‖ ^ 2 : ℝ) = _
  have he' : (‖∑' m, z m‖ ^ 2 : ℝ) = ∑' q : ℕ × ℕ, (z q.1 * star (z q.2)).re := by
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using he
  rw [he']
  apply tsum_congr
  intro q
  rw [ENNReal.toReal_mul]
  have hx : t * Y q.1 - t * Y q.2 = t * (Y q.1 - Y q.2) := by ring
  simp only [z, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [show
    ((binConditional Q w b q.1).toReal : ℂ) * phase (t * Y q.1) *
        ((starRingEnd ℂ) (phase (t * Y q.2)) * ((binConditional Q w b q.2).toReal : ℂ)) =
      (((binConditional Q w b q.1).toReal * (binConditional Q w b q.2).toReal : ℝ) : ℂ) *
        (phase (t * Y q.1) * star (phase (t * Y q.2))) by
          simp only [Complex.star_def, Complex.ofReal_mul]
          ring]
  rw [phase_sub, hx, Complex.re_ofReal_mul, phase, Complex.exp_ofReal_mul_I_re]

private def jointMass (Q : Finset ℕ) (w : ℝ → ℝ) (q : ℕ × ℤ × ℕ) : ℝ≥0∞ :=
  binJoint Q w q.1 q.2.1 q.2.2

private theorem jointMass_sum {Q : Finset ℕ} {w : ℝ → ℝ}
    (hQ : IsPrimeSet Q) (hw : IsBinWindow w) : (∑' q, jointMass Q w q) = 1 := by
  obtain ⟨law, hlaw⟩ := (binLaw Q w hQ hw).2.2.2
  have he (q : ℕ × ℤ × ℕ) : jointMass Q w q = law q := by
    rcases q with ⟨m,b,m'⟩
    exact (hlaw m b m').symm
  simp_rw [he]
  exact law.tsum_coe

/-- The two conditional draws give the squared modulus of their common phase mean. -/
private theorem phaseEnergy_eq_joint {Q : Finset ℕ} {w : ℝ → ℝ}
    (hQ : IsPrimeSet Q) (hw : IsBinWindow w) (Y : ℕ → ℝ) (t : ℝ) :
    phaseEnergy Q w Y t =
      ∑' q : ℕ × ℤ × ℕ, (jointMass Q w q).toReal * Real.cos (t * (Y q.1 - Y q.2.2)) := by
  let g (q : ℕ × ℤ × ℕ) :=
    (jointMass Q w q).toReal * Real.cos (t * (Y q.1 - Y q.2.2))
  have hg : Summable g := weighted_summable
    ((jointMass_sum hQ hw).trans_ne ENNReal.one_ne_top)
    (fun q => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t * (Y q.1 - Y q.2.2)))
  unfold phaseEnergy
  change _ = ∑' q, g q
  rw [← swapBin.symm.tsum_eq g]
  change _ = ∑' q, (g ∘ swapBin.symm) q
  rw [(hg.comp_injective swapBin.symm.injective).tsum_prod]
  apply tsum_congr
  intro b
  rw [conditionalPhase_sq ((binLaw Q w hQ hw).2.1 b), ← tsum_mul_left]
  apply tsum_congr
  intro q
  simp [g, swapBin, jointMass, BinExperimentSpec.binJoint, ENNReal.toReal_mul, mul_assoc]

/-- Integrate the joint characteristic function and retain its large values. -/
private theorem energy_detects_frequency {Q : Finset ℕ} {w : ℝ → ℝ}
    (hQ : IsPrimeSet Q) (hw : IsBinWindow w) (Y : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hprob : ENNReal.ofReal δ ≤ smallBall Q w Y) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (-1) 1 ∧
      ENNReal.ofReal (δ / 8) ≤ volume E ∧ ∀ t ∈ E, δ / 8 ≤ phaseEnergy Q w Y t := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let a := jointMass Q w
  have ha : (∑' q, a q) = 1 := jointMass_sum hQ hw
  have haf := ha.trans_ne ENNReal.one_ne_top
  have has := ENNReal.summable_toReal haf
  let z (q : ℕ × ℤ × ℕ) := Y q.1 - Y q.2.2
  let g (q : ℕ × ℤ × ℕ) (t : ℝ) := Real.cos (t * z q)
  have hcont : Continuous (phaseEnergy Q w Y) := by
    rw [show phaseEnergy Q w Y = _ from funext (phaseEnergy_eq_joint hQ hw Y)]
    exact continuous_tsum (u := fun q => (a q).toReal) (fun q => by fun_prop) has
      (fun q t => by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.abs_cos_le_one _))
  let F (t : ℝ) := 2 * (1-t) * phaseEnergy Q w Y t
  let G (q : ℕ × ℤ × ℕ) (t : ℝ) := (a q).toReal * (2 * (1-t) * g q t)
  have hμ : μ Set.univ = 1 := by simp [μ]
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hmem : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hG (q : ℕ × ℤ × ℕ) : Continuous (G q) := by dsimp [G,g]; fun_prop
  have hGn (q : ℕ × ℤ × ℕ) : ∀ᵐ t ∂μ, ‖G q t‖ ≤ 2 * (a q).toReal := by
    filter_upwards [hmem] with t ht
    have h0 : 0 ≤ 2 * (1-t) := by linarith [ht.2]
    have h1 : 2 * (1-t) ≤ 2 := by linarith [ht.1]
    simp only [G, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg h0, Real.norm_eq_abs]
    have h := mul_le_of_le_one_right h0 (Real.abs_cos_le_one (t * z q))
    nlinarith [mul_le_mul_of_nonneg_left (h.trans h1) (ENNReal.toReal_nonneg (a := a q))]
  have hGi (q : ℕ × ℤ × ℕ) : Integrable (G q) μ :=
    (integrable_const (2 * (a q).toReal)).mono' (hG q).aestronglyMeasurable (hGn q)
  have hFi : Integrable F μ := by
    have hb : ∀ᵐ t ∂μ, ‖F t‖ ≤ (2 : ℝ) := by
      filter_upwards [hmem] with t ht
      have hnon : 0 ≤ phaseEnergy Q w Y t := tsum_nonneg fun _ => by positivity
      have hw0 : 0 ≤ 2 * (1-t) := by linarith [ht.2]
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg hw0, Real.norm_of_nonneg hnon]
      exact (mul_le_of_le_one_right hw0 (phaseEnergy_le_one hQ hw Y t)).trans (by linarith [ht.1])
    exact (integrable_const (2 : ℝ)).mono' (by
      have : Continuous F := by dsimp [F]; fun_prop
      exact this.aestronglyMeasurable) hb
  have hGs : Summable (fun q => ∫ t, ‖G q t‖ ∂μ) := by
    apply (has.mul_left 2).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro q
    calc
      _ ≤ ∫ _ : ℝ, 2 * (a q).toReal ∂μ :=
        integral_mono_ae (hGi q).norm (integrable_const _) (hGn q)
      _ = _ := by simp [Measure.real_def, hμ]
  have hFsum : ∫ t, F t ∂μ = ∑' q, (a q).toReal * triangleKernel (z q) := by
    have hF (t : ℝ) : F t = ∑' q, G q t := by
      simp only [F, phaseEnergy_eq_joint hQ hw, ← tsum_mul_left]
      exact tsum_congr fun q => by dsimp [G,g,z,a]; ring
    simp_rw [hF]
    rw [← integral_tsum_of_summable_integral_norm hGi hGs]
    apply tsum_congr
    intro q
    rw [show (fun t => G q t) = fun t => (a q).toReal * (2*(1-t)*g q t) by rfl,
      integral_const_mul, triangleKernel, intervalIntegral.integral_of_le (by norm_num)]
  let b (q : ℕ × ℤ × ℕ) := if |z q| ≤ 1 then a q else 0
  have hbfin : (∑' q, b q) ≠ ∞ := ne_top_of_le_ne_top haf
    (ENNReal.tsum_le_tsum fun q => by dsimp [b]; split <;> simp)
  have hbδ : δ ≤ ∑' q, (b q).toReal := by
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hbfin)]
    exact (ENNReal.ofReal_le_iff_le_toReal hbfin).mp hprob
  have hFlo : δ / 2 ≤ ∫ t, F t ∂μ := by
    rw [hFsum]
    calc
      δ / 2 ≤ ∑' q, (b q).toReal / 2 := by rw [tsum_div_const]; linarith
      _ ≤ _ := by
        apply ((ENNReal.summable_toReal hbfin).div_const 2).tsum_le_tsum
        · intro q
          by_cases hq : |z q| ≤ 1
          · simp only [b, ite_eq_left hq]
            nlinarith [mul_le_mul_of_nonneg_left (triangleKernel_lower hq)
              (ENNReal.toReal_nonneg (a := a q))]
          · simp [b, hq, mul_nonneg ENNReal.toReal_nonneg (triangleKernel_nonneg _)]
        · apply has.of_norm_bounded
          intro q
          have hk : |triangleKernel (z q)| ≤ 1 := by
            rw [abs_of_nonneg (triangleKernel_nonneg _), ← integral_triangle_weight]
            exact intervalIntegral.integral_mono_on (by norm_num)
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht =>
                mul_le_of_le_one_right (by linarith [ht.2]) (Real.cos_le_one _))
          rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg hk
  let E := Ioc (0 : ℝ) 1 ∩ {t | δ / 8 ≤ phaseEnergy Q w Y t}
  have hE : MeasurableSet E := measurableSet_Ioc.inter (measurableSet_le measurable_const hcont.measurable)
  have hupper : ∫ t, F t ∂μ ≤ δ / 4 + 2 * (volume E).toReal := by
    have hbound : ∀ᵐ t ∂μ, F t ≤ δ / 4 + E.indicator (fun _ => (2 : ℝ)) t := by
      filter_upwards [hmem] with t ht
      have hh (c : ℝ) (hc : 0 ≤ c) (htc : phaseEnergy Q w Y t ≤ c) :
          F t ≤ 2 * c := by
        dsimp [F]
        exact mul_le_mul (by linarith [ht.1]) htc
          (tsum_nonneg fun _ => by positivity) (by norm_num)
      by_cases he : t ∈ E
      · rw [indicator_of_mem he]
        linarith [hh 1 zero_le_one (phaseEnergy_le_one hQ hw Y t)]
      · rw [indicator_of_notMem he, add_zero]
        have ht' : phaseEnergy Q w Y t ≤ δ / 8 := le_of_not_ge (fun h => he ⟨ht,h⟩)
        linarith [hh (δ/8) (by positivity) ht']
    refine (integral_mono_ae hFi ((integrable_const _).add ((integrable_const _).indicator hE))
      hbound).trans_eq ?_
    change (∫ t, δ / 4 + E.indicator (fun _ => (2 : ℝ)) t ∂μ) = _
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hE),
      integral_indicator hE, integral_const, integral_const]
    have heq : E ∩ Ioc (0 : ℝ) 1 = E := inter_eq_left.mpr inter_subset_left
    simp [Measure.real_def, hμ, μ, Measure.restrict_apply hE, heq, smul_eq_mul, mul_comm]
  have hEfin : volume E ≠ ∞ := ne_top_of_le_ne_top (by simp : volume (Ioc (0:ℝ) 1) ≠ ∞)
    (measure_mono inter_subset_left)
  refine ⟨E, hE, fun t ht => ⟨by linarith [ht.1.1], ht.1.2⟩, ?_, fun _ ht => ht.2⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hEfin).mpr (by linarith)


private theorem colourExponentMean {Q : Finset ℕ} (hQ : IsPrimeSet Q) {p : ℕ} (hp : p ∈ Q) :
    (∑' m, colourMass Q m * (primeExponent p m : ℝ≥0∞)) =
      ENNReal.ofReal (1 / ((p : ℝ) - 1)) := by
  have hn (e : ℕ) : (e : ℝ≥0∞) = ∑' j : ℕ, if j < e then 1 else 0 := by
    rw [tsum_eq_sum (s := Finset.range e)]
    · simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.filter_true_of_mem (fun _ => Finset.mem_range.mp), Finset.card_range]
      simp
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [not_lt_of_ge hj]
  have hw (m : ℕ) : colourMass Q m * (primeExponent p m : ℝ≥0∞) =
      ∑' j : ℕ, if j < primeExponent p m then colourMass Q m else 0 := by
    rw [hn (primeExponent p m), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by split <;> simp_all
  simp_rw [hw]
  rw [ENNReal.tsum_comm]
  simp_rw [← Nat.succ_le_iff, colourExponentTail Q hQ p hp, pow_succ', ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
  have hpinv : ((p : ℝ≥0∞)⁻¹) < 1 := by
    rw [ENNReal.inv_lt_one]
    exact_mod_cast (hQ p hp).one_lt
  have he : (p : ℝ≥0∞)⁻¹ * (1 - (p : ℝ≥0∞)⁻¹)⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top hpinv.ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hpinv).ne')
  apply (ENNReal.toReal_eq_toReal_iff' he ENNReal.ofReal_ne_top).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hpinv.le
    ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [ENNReal.toReal_ofReal (show 0 ≤ 1 / ((p : ℝ) - 1) from by
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity)]
  have : (p : ℝ) ≠ 0 := by linarith
  have : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by
    have h : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    norm_num at h
    linarith
  field_simp

private theorem log_nat_nonneg (m : ℕ) : 0 ≤ Real.log m := by
  cases m with
  | zero => simp
  | succ m =>
    apply Real.log_nonneg
    exact_mod_cast Nat.succ_pos m

private theorem colourLogMean_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (Q : Finset ℕ), 3 ≤ N →
      IsPrimeSet Q → (∀ p ∈ Q, p ≤ N) →
      (∑' m, colourMass Q m * ENNReal.ofReal (Real.log m)) ≤
        ENNReal.ofReal (K * Real.log N) := by
  obtain ⟨B, hB, hM⟩ := PrimeEstimates.weightedMertens
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let K := 2 * (1 + B / Real.log 3)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro N Q hN hQ hQN
  have h (m : ℕ) : colourMass Q m * ENNReal.ofReal (Real.log m) =
      ∑ p ∈ Q, colourMass Q m * (primeExponent p m : ℝ≥0∞) *
        ENNReal.ofReal (Real.log p) := by
    by_cases hm : SupportedOnPrimes m Q
    · have hlog : Real.log m = ∑ p ∈ Q, (primeExponent p m : ℝ) * Real.log p := by
        rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
        apply Finset.sum_subset
        · intro p hp
          rw [Nat.support_factorization] at hp
          exact hm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        · intro p _ hp
          rw [Finsupp.notMem_support_iff] at hp
          simp [hp]
      rw [hlog, ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
    · simp [BinExperimentSpec.colourMass, hm]
  simp_rw [h]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [ENNReal.tsum_mul_right]
  rw [Finset.sum_congr rfl (fun p hp => by rw [colourExponentMean hQ hp])]
  rw [show (∑ p ∈ Q, ENNReal.ofReal (1 / ((p : ℝ) - 1)) * ENNReal.ofReal (Real.log p)) =
      ENNReal.ofReal (∑ p ∈ Q, 1 / ((p : ℝ) - 1) * Real.log p) by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p hp => by
      have : (1 : ℝ) < p := by exact_mod_cast (hQ p hp).one_lt
      exact mul_nonneg (by positivity) (log_nat_nonneg p))]
    apply Finset.sum_congr rfl
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (hQ p hp).one_lt
    rw [ENNReal.ofReal_mul (by positivity)]]
  apply ENNReal.ofReal_le_ofReal
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hln := Real.log_le_log (by norm_num : (0:ℝ) < 3) hN'
  have hsub : Q ⊆ LocalUniformity.primesUpTo N := by
    intro p hp
    simpa [LocalUniformity.primesUpTo] using And.intro
      (Finset.mem_Icc.mpr ⟨(hQ p hp).pos, (hQN p hp).trans (by simp)⟩ :
        p ∈ Finset.Icc 1 ⌊(N : ℝ)⌋₊) (hQ p hp)
  calc
    _ ≤ ∑ p ∈ Q, 2 * (Real.log p / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hQ p hp).two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have hp1 : (0 : ℝ) < (p:ℝ)-1 := by linarith
      rw [one_div, ← div_eq_inv_mul, ← mul_div_assoc]
      apply (div_le_div_iff₀ hp1 hp0).mpr
      nlinarith [mul_nonneg (log_nat_nonneg p) (sub_nonneg.mpr hp2)]
    _ ≤ 2 * ∑ p ∈ LocalUniformity.primesUpTo N, Real.log p / (p : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (by norm_num) (div_nonneg (log_nat_nonneg p) (Nat.cast_nonneg _))
    _ ≤ 2 * (Real.log N + B) := by linarith [(abs_le.mp (hM N hN')).2]
    _ ≤ K * Real.log N := by
      dsimp [K]
      have := mul_le_mul_of_nonneg_left hln (show 0 ≤ B / Real.log 3 by positivity)
      rw [div_mul_cancel₀ B hl3.ne'] at this
      nlinarith


/-- Interpolate the selected bin coefficients with translates of the smooth window. -/
private def binTest (w : ℝ → ℝ) (S : Finset ℤ) (z : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ b ∈ S, z b * (w (x - b) : ℂ)

private theorem binTest_smooth {w : ℝ → ℝ} (hw : IsBinWindow w) (S : Finset ℤ) (z : ℤ → ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (binTest w S z) := by
  unfold binTest
  apply ContDiff.sum
  intro b _
  exact contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (hw.1.comp (contDiff_id.sub contDiff_const)))

private theorem binTest_norm {w : ℝ → ℝ} (hw : IsBinWindow w) (S : Finset ℤ)
    (z : ℤ → ℂ) (hz : ∀ b, ‖z b‖ ≤ 1) (x : ℝ) : ‖binTest w S z x‖ ≤ 1 := by
  calc
    _ ≤ ∑ b ∈ S, ‖z b * (w (x - b) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ S, w (x-b) := by
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.2.1 _)]
      exact mul_le_of_le_one_left (hw.2.1 _) (hz b)
    _ ≤ 1 := by
      rw [← (hw.2.2.2 x).tsum_eq]
      exact (hw.2.2.2 x).summable.sum_le_tsum S (fun b _ => hw.2.1 _)

private theorem binTest_support {w : ℝ → ℝ} (hw : IsBinWindow w) (J : ℤ) (z : ℤ → ℂ) :
    tsupport (binTest w (Finset.Icc (-1) J) z) ⊆ Icc (-2 : ℝ) ((J : ℝ) + 1) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro b hb
  have hbk := Finset.mem_Icc.mp hb
  have hbl : (-1 : ℝ) ≤ b := by exact_mod_cast hbk.1
  have hbu : (b : ℝ) ≤ J := by exact_mod_cast hbk.2
  have hz : w (x - b) = 0 := by
    by_contra hne
    have hwin := hw.2.2.1 hne
    exact h ⟨by linarith [hwin.1], by linarith [hwin.2]⟩
  simp [hz]

private theorem binTest_deriv_bound {w : ℝ → ℝ} (hw : IsBinWindow w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Finset ℤ) (z : ℤ → ℂ), (∀ b, ‖z b‖ ≤ 1) →
      ∀ x, ‖deriv (binTest w S z) x‖ ≤ D := by
  have hts : tsupport w ⊆ Icc (-1 : ℝ) 1 := closure_minimal hw.2.2.1 isClosed_Icc
  have hsm : Continuous (deriv w) := hw.1.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hsm.continuousOn
  let B := max A 0
  have hB : 0 ≤ B := le_max_right _ _
  have hw' (x : ℝ) : ‖deriv w x‖ ≤ B := by
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · exact (hA x hx).trans (le_max_left _ _)
    · rw [deriv_of_notMem_tsupport (fun h => hx (hts h)), norm_zero]
      exact hB
  refine ⟨3 * B, by positivity, ?_⟩
  intro S z hz x
  -- At most three translates of the derivative can contribute at any point.
  let V := Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1)
  let F (b : ℤ) := z b * Complex.ofReal (deriv w (x-b))
  have hd (b : ℤ) : HasDerivAt (fun y : ℝ => z b * (w (y-b) : ℂ)) (F b) x := by
    have hlin : HasDerivAt (fun y : ℝ => y - (b : ℝ)) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (b : ℝ)
    have h := ((hw.1.differentiable (by simp) _).hasDerivAt.comp x hlin)
    simpa [F, Function.comp_def] using ((h.ofReal_comp).const_mul (z b))
  have hder : deriv (binTest w S z) x = ∑ b ∈ S, F b :=
    (HasDerivAt.fun_sum (fun b _ => hd b)).deriv
  have hzV (b : ℤ) (hb : b ∉ V) : F b = 0 := by
    have hnot : x - (b : ℝ) ∉ Icc (-1 : ℝ) 1 := by
      intro h
      apply hb
      have hfl := Int.floor_le x
      have hfu := Int.lt_floor_add_one x
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast (show (⌊x⌋ : ℝ) - 1 ≤ b by linarith [h.2])
      · have hu : (b : ℝ) < (⌊x⌋ : ℝ) + 2 := by linarith [h.1]
        have : b < ⌊x⌋ + 2 := by exact_mod_cast hu
        omega
    simp [F, deriv_of_notMem_tsupport (fun h => hnot (hts h))]
  rw [hder, ← Finset.sum_subset (Finset.inter_subset_left : S ∩ V ⊆ S)
    (fun b hb h => hzV b (fun hv => h (Finset.mem_inter.mpr ⟨hb,hv⟩)))]
  calc
    _ ≤ ∑ b ∈ S ∩ V, ‖F b‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ S ∩ V, B := by
      apply Finset.sum_le_sum
      intro b _
      dsimp only [F]
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz b)).trans (hw' _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : V.card = 3 := by
        dsimp [V]
        rw [Int.card_Icc, show ⌊x⌋ + 1 + 1 - (⌊x⌋ - 1) = 3 by omega]
        rfl
      have hh := Finset.card_le_card (Finset.inter_subset_right : S ∩ V ⊆ V)
      rw [hcard] at hh
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hB

private theorem l2Norm_le_of_support {f : ℝ → ℂ} (hf : Continuous f)
    {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) (hs : tsupport f ⊆ Icc a b)
    (hn : ∀ x, ‖f x‖ ≤ B) : l2Norm f ≤ B * Real.sqrt (b-a) := by
  have hcp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hcp.mono' (fun x hx => by
      by_contra h
      have : f x = 0 := Function.notMem_support.mp (fun hs => h (subset_closure hs))
      simp [Function.mem_support, this] at hx)
  have hi : Integrable ((Icc a b).indicator (fun _ => B^2)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hh : (∫ x, ‖f x‖ ^ 2) ≤ B^2 * (b-a) := by
    calc
      _ ≤ ∫ x, (Icc a b).indicator (fun _ => B^2) x := by
        apply integral_mono hsq hi
        intro x
        by_cases hx : x ∈ Icc a b
        · rw [indicator_of_mem hx]
          exact pow_le_pow_left₀ (norm_nonneg _) (hn x) _
        · rw [indicator_of_notMem hx]
          have hzero : f x = 0 := Function.notMem_support.mp
            (fun h => hx (hs (subset_closure h)))
          simp [hzero]
      _ = _ := by simp [integral_indicator measurableSet_Icc, Measure.real_def,
                       ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
  simpa [l2Norm, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] using Real.sqrt_le_sqrt hh


set_option maxHeartbeats 500000 in
private theorem binTest_mean {Q : Finset ℕ} {w : ℝ → ℝ} (hQ : IsPrimeSet Q)
    (hw : IsBinWindow w) (Y : ℕ → ℝ) (t : ℝ) (S : Finset ℤ) :
    logTestMean Q Y t (binTest w S (fun b => star (conditionalPhase Q w Y t b))) =
      ((∑ b ∈ S, (binMass Q w b).toReal * ‖conditionalPhase Q w Y t b‖ ^ 2 : ℝ) : ℂ) := by
  let a (b : ℤ) := conditionalPhase Q w Y t b
  let v (m : ℕ) := phase (t * Y m)
  let σ (m : ℕ) (b : ℤ) := (colourMass Q m * binWeight w m b).toReal
  have hs (b : ℤ) : ∑' m, σ m b • v m = (binMass Q w b).toReal • a b := by
    simp only [a, conditionalPhase]
    rw [← tsum_const_smul'' _]
    apply tsum_congr
    intro m
    rw [smul_smul, ← ENNReal.toReal_mul, binMass_mul_conditional Q hQ hw]
    rfl
  have hterm (b : ℤ) : Summable fun m => σ m b • (v m * star (a b)) :=
    weighted_summable (a := fun m => colourMass Q m * binWeight w m b)
      (f := fun m => v m * star (a b)) (C := ‖a b‖)
      (ENNReal.ne_top_of_tsum_ne_top ((binMass_tsum Q hQ hw).trans_ne ENNReal.one_ne_top) b)
      (fun m => by simp [v, norm_phase])
  have he (m : ℕ) :
      (colourMass Q m).toReal • (v m * binTest w S (fun b => star (a b)) (Real.log m)) =
        ∑ b ∈ S, σ m b • (v m * star (a b)) := by
    rw [binTest, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [σ, ENNReal.toReal_mul, BinExperimentSpec.binWeight,
      ENNReal.toReal_ofReal (hw.2.1 _), Complex.real_smul, Complex.ofReal_mul]
    ring
  change (∑' m, (colourMass Q m).toReal • (v m * binTest w S (fun b => star (a b)) (Real.log m))) = _
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun b _ => hterm b), Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [← smul_mul_assoc]
  rw [tsum_mul_right, hs, smul_mul_assoc, Complex.star_def, Complex.mul_conj']
  simp [Complex.real_smul, a]

private theorem binMass_tail {Q : Finset ℕ} {w : ℝ → ℝ} (hw : IsBinWindow w)
    {T : ℝ} (hT : 0 < T) (J : ℤ) (hJ : T + 1 ≤ (J : ℝ)) :
    (∑' b : ℤ, if b ∈ Finset.Icc (-1) J then 0 else binMass Q w b) ≤
      ENNReal.ofReal (1/T) * ∑' m, colourMass Q m * ENNReal.ofReal (Real.log m) := by
  let S := Finset.Icc (-1 : ℤ) J
  have hb (b : ℤ) : (if b ∈ S then 0 else binMass Q w b) =
      ∑' m, colourMass Q m * (if b ∈ S then 0 else binWeight w m b) := by
    by_cases h : b ∈ S <;> simp [h, BinExperimentSpec.binMass]
  change (∑' b : ℤ, if b ∈ S then 0 else binMass Q w b) ≤ _
  simp_rw [hb]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [ENNReal.tsum_mul_left, mul_left_comm]
  gcongr
  rw [← ENNReal.ofReal_mul (by positivity)]
  by_cases hlog : Real.log m ≤ T
  · have hwzero (b : ℤ) : (if b ∈ S then 0 else binWeight w m b) = 0 := by
      by_cases hs : b ∈ S
      · simp [hs]
      · simp only [hs, ite_false, BinExperimentSpec.binWeight]
        suffices h : w (Real.log m - b) = 0 by simp [h]
        by_contra h
        have hwin := hw.2.2.1 h
        apply hs
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact_mod_cast (show (-1 : ℝ) ≤ b by linarith [hwin.2, log_nat_nonneg m])
        · exact_mod_cast (show (b : ℝ) ≤ J by linarith [hwin.1])
    simp [hwzero]
  · calc
      _ ≤ ∑' b : ℤ, binWeight w m b :=
        ENNReal.tsum_le_tsum (fun b => by split <;> simp)
      _ = 1 := binWeight_tsum hw m
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hT, one_mul]
        exact le_of_not_ge hlog

private theorem truncated_energy {Q : Finset ℕ} {w : ℝ → ℝ} (hQ : IsPrimeSet Q)
    (hw : IsBinWindow w) (Y : ℕ → ℝ) (t : ℝ) (S : Finset ℤ) {ε : ℝ}
    (hε : 0 ≤ ε)
    (htail : (∑' b : ℤ, if b ∈ S then 0 else binMass Q w b) ≤ ENNReal.ofReal ε) :
    phaseEnergy Q w Y t ≤
      (∑ b ∈ S, (binMass Q w b).toReal * ‖conditionalPhase Q w Y t b‖ ^ 2) + ε := by
  let g (b : ℤ) := (binMass Q w b).toReal * ‖conditionalPhase Q w Y t b‖ ^ 2
  let a (b : ℤ) := if b ∈ S then 0 else binMass Q w b
  have hg (b : ℤ) : 0 ≤ g b := by dsimp [g]; positivity
  have hgb (b : ℤ) : g b ≤ (binMass Q w b).toReal := by
    have hb : ‖conditionalPhase Q w Y t b‖ ≤ 1 :=
      weighted_tsum_norm_le ((binLaw Q w hQ hw).2.1 b) (fun m => le_of_eq (norm_phase (t*Y m)))
    dsimp [g]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg
      (by nlinarith [hb, norm_nonneg (conditionalPhase Q w Y t b)])
  have ha : (∑' b, a b) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htail
  have has := ENNReal.summable_toReal ha
  let u (b : ℤ) := if b ∈ S then g b else 0
  let v (b : ℤ) := if b ∈ S then 0 else g b
  have hu : Summable u := summable_of_ne_finset_zero (s := S) (fun b hb => by simp [u, hb])
  have hvb (b : ℤ) : v b ≤ (a b).toReal := by
    by_cases hb : b ∈ S <;> simp [v, a, hb, hgb]
  have hv : Summable v := has.of_nonneg_of_le (fun b => by dsimp [v]; split <;> simp [hg]) hvb
  have hsum : phaseEnergy Q w Y t = (∑' b, u b) + ∑' b, v b := by
    rw [← hu.tsum_add hv]
    apply tsum_congr
    intro b
    by_cases h : b ∈ S <;> simp [u,v,h,g]
  have hu' : (∑' b, u b) = ∑ b ∈ S, g b := by
    rw [tsum_eq_sum (s := S) (fun b hb => by simp [u,hb])]
    exact Finset.sum_congr rfl (fun b hb => by simp [u,hb])
  rw [hsum,hu']
  apply add_le_add_right
  exact (hv.tsum_le_tsum hvb has).trans (by
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top ha)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq (ENNReal.toReal_ofReal hε))

theorem frequencySet : FrequencySetSpec.frequencySetStatement := by
  refine ⟨1/16, by norm_num, ?_⟩
  intro w hw δ hδ
  obtain ⟨K, hK, hmom⟩ := colourLogMean_bound
  obtain ⟨D, hD, hd⟩ := binTest_deriv_bound hw
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let L := 16 * K / δ
  have hL : 0 < L := by dsimp [L]; positivity
  let A := L + 5 / Real.log 3
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(1+D) * Real.sqrt A, by positivity, ?_⟩
  intro N P Q hN hP hsub hQN d a u η _ Y hp
  have hQ : IsPrimeSet Q := fun p h => hP p (hsub h)
  obtain ⟨E, hE, hEsub, hEvol, hEenergy⟩ := energy_detects_frequency hQ hw Y hδ hp
  refine ⟨E, hE, hEsub, (ENNReal.ofReal_le_ofReal (by linarith)).trans hEvol, ?_⟩
  intro t ht
  have he := hEenergy t ht
  refine ⟨by linarith, ?_⟩
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 3) hN'
  have hlog' : 0 < Real.log N := hl3.trans_le hlog
  let T := L * Real.log N
  have hT : 0 < T := by dsimp [T]; positivity
  -- Truncate the bin coefficients beyond the logarithmic cutoff.
  let J : ℤ := ⌈T+1⌉
  let S := Finset.Icc (-1) J
  let z (b : ℤ) := star (conditionalPhase Q w Y t b)
  let f := binTest w S z
  have hJ : T + 1 ≤ (J : ℝ) := Int.le_ceil _
  have hJ' : (J : ℝ) < T + 2 := by
    have := Int.ceil_lt_add_one (T+1)
    dsimp [J]
    linarith
  have hlen : (J : ℝ) + 1 - (-2) ≤ A * Real.log N := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 5 / Real.log 3)
    rw [div_mul_cancel₀ 5 hl3.ne'] at h
    dsimp [A,T] at *
    nlinarith
  have htail := (binMass_tail hw hT J hJ).trans
    (mul_le_mul_right (hmom N Q hN hQ hQN) (ENNReal.ofReal (1/T)))
  rw [← ENNReal.ofReal_mul (by positivity), show 1 / T * (K * Real.log N) = δ / 16 by
    dsimp [T,L]
    field_simp] at htail
  have hs := truncated_energy hQ hw Y t S (by positivity : 0 ≤ δ / 16) htail
  have hz (b : ℤ) : ‖z b‖ ≤ 1 := by
    change ‖star (conditionalPhase Q w Y t b)‖ ≤ 1
    rw [norm_star]
    exact weighted_tsum_norm_le ((binLaw Q w hQ hw).2.1 b)
      (fun m => le_of_eq (norm_phase (t * Y m)))
  have hf := binTest_smooth hw S z
  have hfs := binTest_support hw J z
  have hfcp : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hfs
  have hnorm := binTest_norm hw S z hz
  refine ⟨f, hf, hfcp, hnorm, ?_, ?_⟩
  · rw [show logTestMean Q Y t f = _ from binTest_mean hQ hw Y t S, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    linarith
  · have hjlo : (-2 : ℝ) ≤ (J : ℝ) + 1 := by linarith
    have h₁ := l2Norm_le_of_support hf.continuous hjlo zero_le_one hfs hnorm
    have h₂ := l2Norm_le_of_support (hf.continuous_deriv (by simp)) hjlo hD
      (tsupport_deriv_subset.trans hfs) (hd S z hz)
    calc
      _ ≤ (1+D) * Real.sqrt ((J : ℝ) + 1 - (-2)) := by linarith
      _ ≤ (1+D) * Real.sqrt (A * Real.log N) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen) (by positivity)
      _ = _ := by rw [Real.sqrt_mul hA.le, mul_assoc]

end

end ArithmeticShiftLaws
