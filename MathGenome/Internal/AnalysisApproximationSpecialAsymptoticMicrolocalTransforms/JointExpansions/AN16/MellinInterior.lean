import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MellinInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_01

open MeasureTheory Set Filter Topology
noncomputable section
namespace JointExpansions.AN16
def Transforms.mellinExponents := JointExpansions.AN16.mellinExponents

private def term (f : ℝ → ℂ) (k : ℕ) (s : ℂ) (x : ℝ) :=
  (Real.log x : ℂ) ^ k * mellinKernel f s x

variable {f : ℝ → ℂ} {s : ℂ}

private lemma term_meas (hf : AEStronglyMeasurable f logMeasure) (k : ℕ) (z : ℂ) :
    AEStronglyMeasurable (term f k z) logMeasure :=
  (show Measurable (fun x : ℝ => (Real.log x : ℂ)^k) by fun_prop).aestronglyMeasurable.mul
    ((show Measurable (fun x : ℝ => Complex.exp (z * Real.log x)) by fun_prop).aestronglyMeasurable.mul hf)

private lemma term_norm (f : ℝ → ℂ) (k : ℕ) (z : ℂ) (x : ℝ) :
    ‖term f k z x‖ = Real.exp (z.re * Real.log x) * (|Real.log x| ^ k * ‖f x‖) := by
  simp [term, mellinKernel, Complex.norm_exp]
  ring

private lemma between_bound (f : ℝ → ℂ) (k : ℕ) {a b : ℝ} (ha : a ≤ s.re)
    (hb : s.re ≤ b) (x : ℝ) :
    ‖term f k s x‖ ≤ ‖term f k a x‖ + ‖term f k b x‖ := by
  simp only [term_norm, Complex.ofReal_re]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rcases le_total 0 (Real.log x) with h | h
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb h))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ha h))
      (Real.exp_pos _).le

private lemma term_zero (hs : s.re ∈ mellinExponents f) :
    Integrable (term f 0 s) logMeasure := by
  unfold term
  simpa using (mellinBridge f s).2.mpr (absoluteMellin f s hs)

private lemma connected_exp (f : ℝ → ℂ) : OrdConnected (mellinExponents f) := by
  constructor
  intro a ha b hb c hc
  change MellinMem a 1 f at ha
  have hm := ha.2.2.1
  have hi : Integrable (term f 0 c) logMeasure :=
    ((term_zero (s := a) ha).norm.add (term_zero (s := b) hb).norm).mono'
      (term_meas hm 0 _) (Eventually.of_forall (between_bound f 0 (s := c) hc.1 hc.2))
  have hw : AEStronglyMeasurable (mellinWeight c f) logMeasure :=
    (show Measurable (fun x : ℝ => Real.exp (c * Real.log x)) by fun_prop).aestronglyMeasurable.smul hm
  refine ⟨ha.1, ha.2.1, hm, ?_⟩
  unfold mellinNorm
  rw [show eLpNorm (mellinWeight c f) 1 logMeasure = eLpNorm (term f 0 c) 1 logMeasure from
    eLpNorm_congr_norm_ae hw hi.aestronglyMeasurable (by
      filter_upwards with x
      simp [term_norm, mellinWeight, Complex.norm_exp])]
  exact memLp_one_iff_integrable.mpr hi

private lemma neighbors {c : ℝ} {E : Set ℝ} (hc : c ∈ interior E) :
    ∃ d : ℝ, 0 < d ∧ c - d ∈ interior E ∧ c + d ∈ interior E := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  refine ⟨r/2, by positivity, h ?_, h ?_⟩ <;>
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] <;> constructor <;> linarith

private lemma step_bound (f : ℝ → ℂ) (k : ℕ) (s : ℂ) {d : ℝ} (hd : 0 < d) (x : ℝ) :
    ‖term f (k+1) s x‖ ≤ d⁻¹ *
      (‖term f k (s.re - d : ℝ) x‖ + ‖term f k (s.re + d : ℝ) x‖) := by
  simp only [term_norm, Complex.ofReal_re, pow_succ]
  rw [le_inv_mul_iff₀ hd, ← add_mul]
  have h : d * |Real.log x| ≤ Real.exp (d * |Real.log x|) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ = (Real.exp (s.re * Real.log x) * (d * |Real.log x|)) *
        (|Real.log x| ^ k * ‖f x‖) := by ring
    _ ≤ (Real.exp (s.re * Real.log x) * Real.exp (d * |Real.log x|)) *
        (|Real.log x| ^ k * ‖f x‖) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.exp_add]
      rcases le_total 0 (Real.log x) with hx | hx
      · rw [abs_of_nonneg hx, ← add_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [abs_of_nonpos hx, mul_neg, ← sub_eq_add_neg, ← sub_mul]
        exact le_add_of_nonneg_right (Real.exp_pos _).le

private lemma term_int (hs : s.re ∈ interior (mellinExponents f)) (k : ℕ) :
    Integrable (term f k s) logMeasure := by
  induction k generalizing s with
  | zero => exact term_zero (interior_subset hs)
  | succ k ih =>
    obtain ⟨d, hd, ha, hb⟩ := neighbors hs
    have hm : MellinMem s.re 1 f := (show s.re ∈ mellinExponents f from interior_subset hs)
    exact (((ih (s := ↑(s.re - d)) ha).norm.add
      (ih (s := ↑(s.re + d)) hb).norm).const_mul d⁻¹).mono'
        (term_meas hm.2.2.1 _ _) (Eventually.of_forall (step_bound f k s hd))

private lemma term_deriv (hs : s.re ∈ interior (mellinExponents f)) (k : ℕ) :
    HasDerivAt (fun z => ∫ x, term f k z x ∂logMeasure)
      (∫ x, term f (k+1) s x ∂logMeasure) s := by
  obtain ⟨d, hd, ha, hb⟩ := neighbors hs
  have hm : MellinMem s.re 1 f := (show s.re ∈ mellinExponents f from interior_subset hs)
  have hn : Complex.re ⁻¹' Ioo (s.re - d) (s.re + d) ∈ 𝓝 s :=
    Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hi := (term_int (s := ↑(s.re - d)) ha (k+1)).norm.add
    (term_int (s := ↑(s.re + d)) hb (k+1)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := term f k)
    (F' := term f (k+1)) hn (Eventually.of_forall (term_meas hm.2.2.1 k))
    (term_int hs k) (term_meas hm.2.2.1 _ _) ?_ hi ?_).2
  · filter_upwards with x
    intro z hz
    change z.re ∈ Ioo _ _ at hz
    exact between_bound f _ hz.1.le hz.2.le x
  · filter_upwards with x
    intro z _
    unfold term mellinKernel
    convert ((((hasDerivAt_id' z).mul_const (Real.log x : ℂ)).cexp).mul_const (f x)).const_mul
      ((Real.log x : ℂ)^k) using 1
    ring

theorem mellinInterior : Expected.mellinInterior := by
  intro f
  refine ⟨connected_exp f, ?_, ?_⟩
  · intro s hs
    have h := (term_deriv hs 0).differentiableAt
    unfold term at h
    unfold mellinTransform
    simpa using! h.differentiableWithinAt
      (s := {z : ℂ | z.re ∈ interior (mellinExponents f)})
  · intro s hs k
    refine ⟨term_int hs k, ?_⟩
    change iteratedDeriv k (mellinTransform f) s = ∫ x, term f k s x ∂logMeasure
    induction k generalizing s with
    | zero => simp [term, mellinTransform]
    | succ k ih =>
      have he : iteratedDeriv k (mellinTransform f) =ᶠ[𝓝 s]
          (fun z => ∫ x, term f k z x ∂logMeasure) := by
        filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hs)] with z hz
        exact ih z hz
      rw [iteratedDeriv_succ, he.deriv_eq, (term_deriv hs k).deriv]
end JointExpansions.AN16
