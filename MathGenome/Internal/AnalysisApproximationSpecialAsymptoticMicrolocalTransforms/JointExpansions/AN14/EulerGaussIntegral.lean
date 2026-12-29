import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EulerGaussIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BETA
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Complex MeasureTheory Filter Topology Set Metric
namespace JointExpansions.AN14
namespace EulerIntegral
def W (b d : ℂ) (t : ℝ) := (t : ℂ) ^ (b-1) * (1-(t : ℂ)) ^ (d-1)
def K (a z : ℂ) (t : ℝ) := (1-z*t) ^ (-a)
abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)
lemma aeT : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
variable {a b c d z : ℂ}

lemma iw (hb : 0 < b.re) (hd : 0 < d.re) : Integrable (W b d) μ :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (beta_integral b d hb hd).1

lemma slit (hz : z ∈ gaussDomain) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1-z*t ∈ slitPlane := by
  rw [mul_comm]
  exact Slit.radial hz ⟨t,ht⟩

lemma disk {w : ℂ} (h : w ∈ ball (0:ℂ) 1) : 1-w ∈ slitPlane := by
  simp at h
  exact Or.inl (by rw [sub_re,one_re]; exact sub_pos.mpr ((re_le_norm w).trans_lt h))

lemma binom (a : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => rising a n / n.factorial * z^n) ((1-z)^(-a)) := by
  let f := fun w : ℂ => (1-w)^(-a)
  have df : DifferentiableOn ℂ f (ball 0 1) := fun w hw =>
    (((hasDerivAt_id' w).const_sub 1).cpow_const (c := -a) (disk hw)).differentiableAt.differentiableWithinAt
  have it (n : ℕ) : EqOn (iteratedDeriv n f)
      (fun w => rising a n * (1-w)^(-a-(n:ℂ))) (ball 0 1) := by
    induction n with
    | zero => intro w _; simp [rising,f]
    | succ n ih =>
      intro w hw
      rw [iteratedDeriv_succ, (ih.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq,
        ((((hasDerivAt_id' w).const_sub 1).cpow_const (c := -a-(n:ℂ)) (disk hw)).const_mul
          (rising a n)).deriv]
      simp only [rising,ascPochhammer_succ_eval,Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]
      ring
  have h := hasSum_taylorSeries_on_ball df (z := z) (by simpa)
  convert h using 1
  funext n
  rw [it n (by simp)]
  simp only [sub_zero,one_cpow,mul_one,smul_eq_mul]
  ring

lemma posAllowed (hb : 0 < b.re) : allowed b := by
  intro n e
  rw [e,neg_re,natCast_re] at hb
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hb

lemma shift (hb : 0 < b.re) (n : ℕ) : 0 < (b+n).re := by
  rw [add_re,natCast_re]
  positivity

lemma bw (hb : 0 < b.re) (hd : 0 < d.re) :
    ∫ t, W b d t ∂μ = Gamma b * Gamma d / Gamma (b+d) := by
  rw [← betaIntegral_eq_Gamma_mul_div b d hb hd, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

def P (b c : ℂ) := Gamma c / (Gamma b * Gamma (c-b))
def E (a b c z : ℂ) := P b c * ∫ t, W b (c-b) t * K a z t ∂μ

lemma moment (hb : 0 < b.re) (hc : b.re < c.re) (a z : ℂ) (n : ℕ) :
    P b c * (∫ t, W (b+n) (c-b) t * (rising a n / n.factorial * z^n) ∂μ) =
      gaussCoeff a b c n * z^n := by
  have h := hb.trans hc
  have hd : 0 < (c-b).re := sub_pos.mpr hc
  rw [integral_mul_const,bw (shift hb n) hd,show b+n+(c-b) = c+n by ring,
    P,gaussCoeff,rising_gamma b (posAllowed hb),rising_gamma c (posAllowed h)]
  have h1 := Gamma_ne_zero_of_re_pos hb
  have h2 := Gamma_ne_zero_of_re_pos hd
  have h3 := Gamma_ne_zero_of_re_pos h
  have h4 := Gamma_ne_zero_of_re_pos (shift h n)
  have h5 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

lemma onDisk (hb : 0 < b.re) (hc : b.re < c.re) (a : ℂ) (hz : ‖z‖ < 1) :
    E a b c z = gaussSeries a b c z := by
  have hd : 0 < (c-b).re := sub_pos.mpr hc
  let u := fun n : ℕ => rising a n / n.factorial * z^n
  let F := fun n : ℕ => fun t => W (b+n) (c-b) t * u n
  have s : Summable (fun n => ‖u n‖) := (binom a hz).summable.norm
  have eq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (n : ℕ) :
      F n t = W b (c-b) t * (u n * (t:ℂ)^n) := by
    dsimp [F,W]
    rw [show b+n-1 = b-1+n by ring,cpow_add _ _ (ofReal_ne_zero.mpr ht.1.ne'),cpow_natCast]
    ring
  have h := hasSum_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun t => W b (c-b) t * K a z t)
    (fun n t => ‖W b (c-b) t‖ * ‖u n‖)
    (fun n => ((iw (shift hb n) hd).mul_const (u n)).aestronglyMeasurable)
    (by
      intro n
      filter_upwards [aeT] with t ht
      rw [eq t ht,norm_mul,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ ht.1.le ht.2.le)) (norm_nonneg _))
    (Eventually.of_forall fun t => s.mul_left _)
    (by
      simp_rw [s.tsum_mul_left]
      exact (iw hb hd).norm.mul_const _)
    (by
      filter_upwards [aeT] with t ht
      have hz' : ‖z * t‖ < 1 := by
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
        exact (mul_le_of_le_one_right (norm_nonneg _) ht.2.le).trans_lt hz
      simp_rw [eq t ht]
      simpa only [mul_pow,← mul_assoc,u,K] using (binom a hz').mul_left (W b (c-b) t))
  have h' := h.mul_left (P b c)
  dsimp only [F,u] at h'
  simp_rw [moment hb hc] at h'
  exact h'.unique (gauss_disk a b c z (posAllowed (hb.trans hc)) hz).1

lemma ck (a : ℂ) (hz : z ∈ gaussDomain) : ContinuousOn (K a z) (Icc 0 1) :=
  (show ContinuousOn (fun t : ℝ => 1-z*t) (Icc 0 1) by fun_prop).cpow_const
    (fun _ ht => slit hz ht)

lemma ik (hb : 0 < b.re) (hd : 0 < d.re) (a : ℂ) (hz : z ∈ gaussDomain) :
    Integrable (fun t => W b d t * K a z t) μ := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ck a hz)
  exact (iw hb hd).mul_bdd ((ck a hz).mono Ioo_subset_Icc_self |>.aestronglyMeasurable
    measurableSet_Ioo) (aeT.mono fun t ht => hM t (Ioo_subset_Icc_self ht))

def D (a z : ℂ) (t : ℝ) := -a * (1-z*t)^(-a-1) * (-(t:ℂ))

lemma compactBound (g : ℂ → ℝ → ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hD : ContinuousOn (fun p : ℂ × ℝ => g p.1 p.2) (closedBall z r ×ˢ Icc 0 1)) :
    AEStronglyMeasurable (g z) μ ∧ ∃ M : ℝ, ∀ᵐ t ∂μ, ∀ w ∈ closedBall z r, ‖g w t‖ ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hD
  have m : ContinuousOn (g z) (Ioo 0 1) :=
    hD.comp (show ContinuousOn (fun t : ℝ => (z,t)) (Ioo 0 1) by fun_prop)
      (fun _ ht => ⟨mem_closedBall_self hr.le,Ioo_subset_Icc_self ht⟩)
  refine ⟨m.aestronglyMeasurable measurableSet_Ioo,M,?_⟩
  filter_upwards [aeT] with t ht w hw
  exact hM (w,t) ⟨hw,Ioo_subset_Icc_self ht⟩

lemma compactD (a z : ℂ) {r : ℝ} (hr : 0 < r) (hs : closedBall z r ⊆ gaussDomain) :
    AEStronglyMeasurable (D a z) μ ∧ ∃ M : ℝ, ∀ᵐ t ∂μ, ∀ w ∈ closedBall z r, ‖D a w t‖ ≤ M := by
  apply compactBound (D a) z hr
  unfold D
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.cpow_const
    · fun_prop
    · exact fun p hp => slit (hs hp.1) hp.2
  · fun_prop

lemma derivK (a w : ℂ) (hw : w ∈ gaussDomain) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => K a x t) (D a w t) w := by
  simpa only [one_mul,D,K] using
    ((((hasDerivAt_id' w).mul_const (t:ℂ)).const_sub 1).cpow_const (c := -a)
      (slit hw (Ioo_subset_Icc_self ht)))

lemma diff (hb : 0 < b.re) (hc : b.re < c.re) (a : ℂ) :
    DifferentiableOn ℂ (E a b c) gaussDomain := by
  intro z hz
  have hd : 0 < (c-b).re := sub_pos.mpr hc
  have op : IsOpen gaussDomain := isOpen_slitPlane.preimage
    (show Continuous (fun w : ℂ => 1-w) by fun_prop)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
  obtain ⟨m,M,hM⟩ := compactD a z hr hs
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w t => W b (c-b) t * K a w t)
    (F' := fun w t => W b (c-b) t * D a w t)
    (closedBall_mem_nhds z hr)
    ((op.eventually_mem hz).mono fun w hw => (ik hb hd a hw).aestronglyMeasurable)
    (ik hb hd a hz)
    ((iw hb hd).aestronglyMeasurable.mul m)
    (by
      filter_upwards [hM] with t ht w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ht w hw) (norm_nonneg _))
    ((iw hb hd).norm.mul_const M)
    (by
      filter_upwards [aeT] with t ht w hw
      exact (derivK a w (hs hw) t ht).const_mul _)
  exact (h.2.const_mul (P b c)).differentiableAt.differentiableWithinAt

end EulerIntegral
open EulerIntegral

theorem gaussF_euler : Specs.gaussF_euler := by
  intro a b c hb hc z hz
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (ik hb (show 0 < (c-b).re from sub_pos.mpr hc) a hz),?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  have near : E a b c =ᶠ[𝓝 0] gaussSeries a b c := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    exact onDisk hb hc a (by simpa using hw)
  exact ((gaussF_continuation.2 (a,b,c) (posAllowed (hb.trans hc))).2
    (E a b c) (diff hb hc a) near hz).symm

namespace EulerIntegral

lemma endpoint (a b c : ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    W b (c-a-b) t = W b (c-b) t * K a 1 t := by
  have h : 1-(t:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht.2.ne')
  unfold W K
  rw [one_mul, show c-a-b-1 = c-b-1 + -a by ring,cpow_add _ _ h,mul_assoc]

lemma dom (a b c : ℂ) {x t : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    ‖W b (c-b) t * K a x t‖ ≤ ‖W b (c-b) t‖ + ‖W b (c-a-b) t‖ := by
  have h : 0 < 1-t := sub_pos.mpr ht.2
  have h' : 1-t ≤ 1-x*t := sub_le_sub_left (mul_le_of_le_one_left ht.1.le hx.2.le) _
  rw [endpoint a b c ht,norm_mul,norm_mul,K,K,one_mul,← ofReal_mul,← ofReal_one,
    ← ofReal_sub,← ofReal_sub,norm_cpow_eq_rpow_re_of_pos (h.trans_le h'),
    norm_cpow_eq_rpow_re_of_pos h]
  rcases le_total 0 (-a).re with ha|ha
  · exact le_add_of_le_of_nonneg
      (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (h.le.trans h')
        (sub_le_self _ (mul_nonneg hx.1.le ht.1.le)) ha))
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg h.le _))
  · exact le_add_of_nonneg_of_le (norm_nonneg _)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h h' ha) (norm_nonneg _))

lemma realDomain {x : ℝ} (hx : x < 1) : (x : ℂ) ∈ gaussDomain :=
  Or.inl (by rw [sub_re,one_re,ofReal_re]; exact sub_pos.mpr hx)

end EulerIntegral

theorem gaussF_euler_limit : Specs.gaussF_euler_limit := by
  intro a b c hb hc he
  have hd : 0 < (c-b).re := sub_pos.mpr hc
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[<] (1:ℝ))
    (F := fun x : ℝ => fun t => W b (c-b) t * K a x t)
    (f := W b (c-a-b))
    (fun t => ‖W b (c-b) t‖ + ‖W b (c-a-b) t‖)
    (near.mono fun x hx => (ik hb hd a (realDomain hx.2)).aestronglyMeasurable)
    (near.mono fun x hx => aeT.mono fun t ht => dom a b c hx ht)
    ((iw hb hd).norm.add (iw hb he).norm)
    (by
      filter_upwards [aeT] with t ht
      rw [endpoint a b c ht]
      have h : Tendsto (fun x : ℝ => 1-(x:ℂ)*t) (𝓝[<] 1) (𝓝 (1-1*(t:ℂ))) := by
        simpa using (show Continuous (fun x : ℝ => 1-(x:ℂ)*t) by fun_prop).continuousWithinAt
          (x := 1) (s := Iio 1) |>.tendsto
      exact tendsto_const_nhds.mul (h.cpow tendsto_const_nhds
        (by rw [one_mul,← ofReal_one,← ofReal_sub]; exact ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2))))
  have h := lim.const_mul (P b c)
  rw [bw hb he,show b+(c-a-b) = c-a by ring] at h
  have eq : P b c * (Gamma b * Gamma (c-a-b) / Gamma (c-a)) =
      Gamma c * Gamma (c-a-b) / (Gamma (c-a) * Gamma (c-b)) := by
    have h1 := Gamma_ne_zero_of_re_pos hb
    unfold P
    simp only [div_eq_mul_inv,mul_inv]
    ring_nf
    field_simp
  rw [eq] at h
  apply h.congr'
  filter_upwards [near] with x hx
  have e := (gaussF_euler a b c hb hc x (realDomain hx.2)).2
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at e
  exact e.symm

end JointExpansions.AN14
