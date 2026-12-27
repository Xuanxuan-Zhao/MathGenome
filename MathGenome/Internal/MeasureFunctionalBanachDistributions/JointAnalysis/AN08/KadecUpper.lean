import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_KHINTCHINE
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Filter
open scoped ENNReal
namespace JointAnalysis.AN08.KadecUpper
open SignLaw

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private lemma power_integrable {p : ℝ} (hp : 0 < p) (f : Lp ℝ (.ofReal p) μ) :
    Integrable (fun x => ‖f x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma norm_power {p : ℝ} (hp : 0 < p) (f : Lp ℝ (.ofReal p) μ) :
    ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p ∂μ := by
  have h : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_rpow h hp.ne']

private lemma square_rep {p : ℝ} (hp : 0 < p) (f : Lp ℝ (.ofReal p) μ) :
    ∃ g : Lp ℝ (.ofReal (p/2)) μ, (∀ᵐ x ∂μ, g x = f x ^ 2) ∧ ‖g‖ = ‖f‖ ^ 2 := by
  have hm : MemLp (fun x => f x ^ 2) (.ofReal (p/2)) μ := by
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), Real.norm_eq_abs] using
      (Lp.memLp f).norm_rpow_div 2
  let g := hm.toLp _
  have hg : ∀ᵐ x ∂μ, g x = f x ^ 2 := hm.coeFn_toLp
  have hf : 0 ≤ ‖f‖ := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ ‖g‖ := ENNReal.toReal_nonneg
  refine ⟨g, hg, ?_⟩
  apply (Real.rpow_left_inj hg0 (sq_nonneg ‖f‖) (half_pos hp).ne').mp
  have he : (2:ℝ) * (p / 2) = p := by ring
  rw [norm_power (half_pos hp), ← Real.rpow_two ‖f‖, ← Real.rpow_mul hf, he, norm_power hp]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx, norm_pow, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), he]

private lemma average_integral {N : ℕ} (u : (Fin N → Bool) → X → ℝ)
    (hu : ∀ ω, Integrable (u ω) μ) :
    Integrable (fun x => expectation fun ω => u ω x) μ ∧
    (expectation fun ω => ∫ x, u ω x ∂μ) = ∫ x, expectation (fun ω => u ω x) ∂μ := by
  simp only [expectation_eq]
  exact ⟨(integrable_finsetSum _ fun ω _ => hu ω).div_const _,
    by rw [integral_div, integral_finsetSum _ fun ω _ => hu ω]⟩

private lemma signed_ae {N : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : Fin N → Lp ℝ q μ) :
    ∀ᵐ x ∂μ, ∀ ω, signSum w ω x = signSum (fun i => w i x) ω := by
  apply ae_all_iff.mpr
  intro ω
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => sign i ω • w i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (sign i ω) (w i))] with x hx he
  exact hx.trans (Finset.sum_congr rfl fun i _ => he i)

private lemma small_sign {p B : ℝ} (hp : 2 < p) (hB : 0 < B)
    (hk : ∀ (N : ℕ) (a : Fin N → ℝ),
      moment p (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2))
    {N : ℕ} (w : Fin N → Lp ℝ (.ofReal p) μ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ ω, ‖signSum w ω‖ ≤ B * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
  have hp0 : 0 < p := by linarith
  have : Fact (1 ≤ ENNReal.ofReal (p/2)) :=
    ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  choose g hg hn using fun i => square_rep hp0 (w i)
  let G := ∑ i, g i
  have hG : ∀ᵐ x ∂μ, G x = ∑ i, w i x ^ 2 := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ g, ae_all_iff.mpr hg] with x hx he
    exact hx.trans (Finset.sum_congr rfl fun i _ => he i)
  have hnorm : ‖G‖ ≤ ∑ i, ‖w i‖ ^ 2 := by
    simpa only [hn] using norm_sum_le Finset.univ g
  obtain ⟨hint, heq⟩ := average_integral (fun ω x => ‖signSum w ω x‖ ^ p)
    (fun ω => power_integrable hp0 (signSum w ω))
  have hav : expectation (fun ω => ‖signSum w ω‖ ^ p) ≤
      (B * Real.sqrt (∑ i, ‖w i‖ ^ 2)) ^ p := by
    calc
      _ = ∫ x, expectation (fun ω => ‖signSum w ω x‖ ^ p) ∂μ := by
        simp_rw [norm_power hp0]
        exact heq
      _ ≤ ∫ x, B ^ p * ‖G x‖ ^ (p/2) ∂μ := by
        apply integral_mono_ae hint ((power_integrable (half_pos hp0) G).const_mul _)
        filter_upwards [hG, signed_ae w] with x hx hs
        simp only [hs, hx, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
          (s := Finset.univ) (fun i _ => sq_nonneg (w i x)))]
        have hkx := hk N (fun i => w i x)
        unfold moment at hkx
        rw [one_div, Real.rpow_inv_le_iff_of_pos
          (by unfold expectation; positivity) (by positivity) hp0,
          Real.mul_rpow hB.le (Real.sqrt_nonneg _),
          ← Real.rpow_div_two_eq_sqrt p (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (w i x))] at hkx
        simpa only [Real.norm_eq_abs] using hkx
      _ = B ^ p * ‖G‖ ^ (p/2) := by rw [integral_const_mul, norm_power (half_pos hp0)]
      _ ≤ _ := by
        rw [Real.mul_rpow hB.le (Real.sqrt_nonneg _),
          ← Real.rpow_div_two_eq_sqrt p (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg ‖w i‖)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hnorm (half_pos hp0).le) (by positivity)
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hav
  exact ⟨ω, (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).mp hω⟩

theorem upper :
  ∀ p : ℝ, 2 < p → ∃ B : ℝ, 0 < B ∧
    (∀ (N : ℕ) (a : Fin N → ℝ),
      moment p (signSum a) ≤ B * Real.sqrt (∑ i, a i ^ 2)) ∧
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (N : ℕ)
      (v : Fin N → Lp ℝ (ENNReal.ofReal p) μ), (∀ i, ‖v i‖ = 1) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ (b : Fin N → ℝ) (ω : Fin N → Bool),
        ‖∑ i, (sign i ω * b i) • v i‖ ≤ C * ‖∑ i, b i • v i‖) →
      ∀ a : Fin N → ℝ, ‖∑ i, a i • v i‖ ≤ C * B * Real.sqrt (∑ i, a i ^ 2) := by
  intro p hp
  obtain ⟨_, B, _, hB, hk⟩ := D01_KHINTCHINE.khintchine p (by linarith)
  have hu := fun N a => (hk N a).2
  refine ⟨B, hB, hu, ?_⟩
  intro Y _ ν N v hv C hC hc a
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨ω, hω⟩ := small_sign hp hB hu (fun i => a i • v i)
  have rev := hc (fun i => sign i ω * a i) ω
  have cancel (i : Fin N) : sign i ω * (sign i ω * a i) = a i := by
    unfold sign
    split <;> simp
  simp only [cancel] at rev
  simp only [signSum, smul_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs] at hω
  rw [mul_assoc]
  exact rev.trans (mul_le_mul_of_nonneg_left hω hC)

end JointAnalysis.AN08.KadecUpper
