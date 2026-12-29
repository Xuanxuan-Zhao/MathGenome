import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMixtureEstimates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUExistence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
namespace A056.OT.Mixture
open private vp vd vc grad pot from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUExistence
set_option maxHeartbeats 800000
variable {n : ℕ} {μ : ProbabilityMeasure (E n)} {κ t : ℝ}

lemma kernel_pos (hk : 0 ≤ κ) (ht : 0 < t) (x y : E n) : 0 < kernel κ t x y := by
  have := vp hk ht
  unfold kernel
  positivity

lemma kernel_cont (κ t : ℝ) :
    Continuous (fun p : E n × E n => kernel κ t p.1 p.2) := by
  unfold kernel center
  fun_prop

lemma BoundedLaw.int {F : Type} [NormedAddCommGroup F] {f : E n → F}
    (h : BoundedLaw μ) (hf : Continuous f) : Integrable f (μ : Measure (E n)) := by
  obtain ⟨R, _, hR⟩ := h
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const (μ := (μ : Measure (E n))) C).mono' hf.aestronglyMeasurable
  filter_upwards [hR] with y hy
  exact hC y (by simpa using hy)

lemma rho_pos (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    0 < rho μ κ t x := by
  have hc : Continuous (kernel κ t x) := by unfold kernel center; fun_prop
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y => (kernel_pos hk ht x y).le) (h.int hc)).2
  have hs : Function.support (kernel κ t x) = univ := eq_univ_iff_forall.mpr fun y => (kernel_pos hk ht x y).ne'
  rw [hs,measure_univ]; exact zero_lt_one

section
variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {U : Set P}
  {f : P × E n → F}

lemma slice_cont (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    {x : P} (hx : x ∈ U) : Continuous (fun y => f (x,y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (hf.continuousOn.continuousAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,y) ∈ U ×ˢ (univ : Set (E n)) from ⟨hx,trivial⟩))).comp
      (continuous_const.prodMk continuous_id).continuousAt

def dx (f : P × E n → F) (p : P × E n) :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ P (E n))

lemma dx_smooth (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (dx f) (U ×ˢ univ) :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen (ho.prod isOpen_univ)).mp hf).2.clm_comp
    contDiffOn_const

lemma dx_has (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    {x : P} (hx : x ∈ U) (y : E n) : HasFDerivAt (fun z => f (z,y)) (dx f (x,y)) x := by
  have A := (hf.contDiffAt ((ho.prod isOpen_univ).mem_nhds
    (show (x,y) ∈ U ×ˢ (univ : Set (E n)) from ⟨hx,trivial⟩))).differentiableAt (by simp)
  exact A.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))

lemma int_dx (h : BoundedLaw μ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ))
    {x : P} (hx : x ∈ U) :
    HasFDerivAt (fun z => ∫ y, f (z,y) ∂(μ : Measure (E n)))
      (∫ y, dx f (x,y) ∂(μ : Measure (E n))) x := by
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset ho hx
  obtain ⟨R,h₀,hR⟩ := h
  have hm : BoundedLaw μ := ⟨R,h₀,hR⟩
  have hd := dx_smooth ho hf
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0 : E n) R)).exists_bound_of_continuousOn
    (hd.continuousOn.mono (prod_mono hKU (subset_univ _)))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z y => f (z,y))
    (F' := fun z y => dx f (z,y)) (mem_interior_iff_mem_nhds.mp hxK) ?_
    (hm.int (slice_cont ho hf hx)) (slice_cont ho hd hx).aestronglyMeasurable ?_
    (integrable_const C) (ae_of_all _ fun y z hz => dx_has ho hf (hKU hz) y)
  · filter_upwards [ho.mem_nhds hx] with z hz
    exact (slice_cont ho hf hz).aestronglyMeasurable
  · filter_upwards [hR] with y hy
    exact fun z hz => hC (z,y) ⟨hz, by simpa using hy⟩

lemma smooth_int (h : BoundedLaw μ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z => ∫ y, f (z,y) ∂(μ : Measure (E n))) U := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (int_dx h ho hf hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (int_dx h ho hf hx).differentiableAt.differentiableWithinAt,
      by simp, (ih (dx_smooth ho hf)).congr (fun x hx => (int_dx h ho hf hx).fderiv)⟩
end

lemma smooth_kernel (hk : 0 ≤ κ) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × E n) × E n => kernel κ p.1.1 p.1.2 p.2)
      ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
  have hq : ContDiff ℝ ∞ (ouVariance κ) := by
    unfold ouVariance
    split_ifs <;> fun_prop
  intro p hp
  have hpos := vp hk (show 0 < p.1.1 from hp.1.1)
  apply ContDiffAt.contDiffWithinAt
  unfold kernel center
  apply ContDiffAt.mul
  · apply ContDiffAt.rpow_const_of_ne
    · fun_prop
    · exact ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos)
  · apply ContDiffAt.exp
    apply ContDiffAt.div
    · apply ContDiffAt.neg
      exact (contDiff_norm_sq ℝ).contDiffAt.comp p (by fun_prop)
    · fun_prop
    · exact ne_of_gt (mul_pos (by norm_num) hpos)

lemma smooth_rho (h : BoundedLaw μ) (hk : 0 ≤ κ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E n => rho μ κ p.1 p.2) (Ioi 0 ×ˢ univ) :=
  smooth_int h (isOpen_Ioi.prod isOpen_univ) (smooth_kernel hk)

lemma spatial (κ t : ℝ) : ContDiffOn ℝ ∞
    (fun p : E n × E n => kernel κ t p.1 p.2) (univ ×ˢ univ) := by
  apply ContDiff.contDiffOn
  unfold kernel center
  apply ContDiff.mul contDiff_const
  apply ContDiff.exp
  simp_rw [div_eq_mul_inv]
  exact ((ContDiff.norm_sq ℝ (by fun_prop)).neg).mul contDiff_const

lemma kd (κ t : ℝ) (x y u : E n) :
    fderiv ℝ (fun z => kernel κ t z y) x u =
      (ouVariance κ t)⁻¹ * (kernel κ t x y * ⟪center κ t y - x, u⟫) := by
  have H := (((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (center κ t y)).norm_sq.neg).mul_const
    (2 * ouVariance κ t)⁻¹).exp.const_mul ((2 * Real.pi * ouVariance κ t) ^ (-(n : ℝ) / 2)))
  unfold kernel
  simp_rw [div_eq_mul_inv]
  simp only [id_eq, Pi.neg_apply, div_eq_mul_inv] at H
  rw [H.fderiv]
  simp [inner_sub_left]
  <;> ring

lemma int_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (h : BoundedLaw μ) {f : E n × E n → F} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ univ))
    (x u : E n) :
    fderiv ℝ (fun z => ∫ y, f (z,y) ∂(μ : Measure (E n))) x u =
      ∫ y, fderiv ℝ (fun z => f (z,y)) x u ∂(μ : Measure (E n)) := by
  rw [(int_dx h isOpen_univ hf (mem_univ x)).fderiv, ContinuousLinearMap.integral_apply
    (h.int (slice_cont isOpen_univ (dx_smooth isOpen_univ hf) (mem_univ x)))]
  exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [(dx_has isOpen_univ hf (mem_univ x) y).fderiv])

lemma rho_diff (h : BoundedLaw μ) (κ t : ℝ) : Differentiable ℝ (rho μ κ t) :=
  fun x => (int_dx h isOpen_univ (spatial κ t) (mem_univ x)).differentiableAt

lemma score (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    gradient (fun z => Real.log (rho μ κ t z)) x =
      (ouVariance κ t)⁻¹ • (mean μ κ t x - x) := by
  have hp := (rho_pos h hk ht x).ne'
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  have hm : Continuous (center (n := n) κ t) := by unfold center; fun_prop
  apply ext_inner_right ℝ
  intro u
  have Hd : fderiv ℝ (rho μ κ t) x u =
      ∫ y, (ouVariance κ t)⁻¹ * (kernel κ t x y * ⟪center κ t y - x, u⟫) ∂(μ : Measure (E n)) :=
    (int_apply h (spatial κ t) x u).trans (integral_congr_ae (ae_of_all _ fun y => kd κ t x y u))
  rw [inner_gradient_left, (((rho_diff h κ t x).hasFDerivAt).log hp).fderiv,
    smul_apply, Hd, smul_eq_mul, integral_const_mul,
    real_inner_smul_left, inner_sub_left, mean, real_inner_smul_left, real_inner_comm,
    ← integral_inner (𝕜 := ℝ) (h.int (show Continuous (fun y => kernel κ t x y • center κ t y) from hc.smul hm)) u]
  simp_rw [real_inner_smul_right, inner_sub_left, mul_sub]
  rw [integral_sub (h.int (show Continuous (fun y => kernel κ t x y * ⟪center κ t y,u⟫) from hc.mul (hm.inner continuous_const))) ((h.int hc).mul_const _),
    integral_mul_const]
  simp_rw [real_inner_comm u]
  unfold rho at hp ⊢
  field_simp <;> ring
lemma density (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) :
    (ouFlow κ t μ : Measure (E n)) = volume.withDensity (fun x => ENNReal.ofReal (rho μ κ t x)) := by
  ext s hs
  have hmap : Measurable (ouMap (n := n) κ t) := by unfold ouMap; fun_prop
  change ((μ : Measure (E n)).prod (stdGaussian (E n))).map (ouMap κ t) s = _
  rw [Measure.map_apply (hmap) hs,
    Measure.prod_apply ((hmap) hs), withDensity_apply _ hs]
  have he (x : E n) : ENNReal.ofReal (rho μ κ t x) =
      ∫⁻ y, ENNReal.ofReal (kernel κ t x y) ∂(μ : Measure (E n)) :=
    ofReal_integral_eq_lintegral_ofReal (h.int (show Continuous (kernel κ t x) by
      unfold kernel center; fun_prop)) (ae_of_all _ fun y => (kernel_pos hk ht x y).le)
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (kernel κ t x y))
    (kernel_cont κ t).measurable.ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun g : E n => center κ t y + Real.sqrt (ouVariance κ t) • g) := by fun_prop
  change stdGaussian (E n) ((fun g => center κ t y + Real.sqrt (ouVariance κ t) • g) ⁻¹' s) = _
  rw [← Measure.map_apply hm hs, GaussianKernel.density _ _ (vp hk ht), withDensity_apply _ hs]
  rfl

def weighted (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (m x : E n) :=
  ∫ y, kernel κ t x y • (center κ t y - m) ∂(μ : Measure (E n))

lemma weighted_smooth (κ t : ℝ) (m : E n) :
    ContDiffOn ℝ ∞ (fun p : E n × E n => kernel κ t p.1 p.2 • (center κ t p.2 - m))
      (univ ×ˢ univ) :=
  (spatial κ t).smul (by unfold center; fun_prop)

lemma weighted_eq (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (m x : E n) :
    weighted μ κ t m x = rho μ κ t x • (mean μ κ t x - m) := by
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  unfold weighted mean
  rw [smul_sub, smul_inv_smul₀ (rho_pos h hk ht x).ne']
  simp_rw [smul_sub]
  rw [integral_sub (h.int (show Continuous (fun y => kernel κ t x y • center κ t y) by
    unfold center; fun_prop)) ((h.int hc).smul_const m), integral_smul_const]
  rfl

lemma mean_diff (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    DifferentiableAt ℝ (mean μ κ t) x := by
  have d := (int_dx h isOpen_univ (weighted_smooth κ t (0 : E n)) (mem_univ x)).differentiableAt
  simp only [sub_zero] at d
  exact ((rho_diff h κ t x).inv (rho_pos h hk ht x).ne').smul d

lemma weighted_deriv (h : BoundedLaw μ) (κ t : ℝ) (m x u : E n) :
    fderiv ℝ (weighted μ κ t m) x u =
      (ouVariance κ t)⁻¹ • ∫ y, (kernel κ t x y * ⟪center κ t y - x,u⟫) •
        (center κ t y - m) ∂(μ : Measure (E n)) := by
  rw [← integral_smul]
  refine (int_apply h (weighted_smooth κ t m) x u).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  have hd := (dx_has isOpen_univ (spatial κ t) (mem_univ x) y).differentiableAt
  rw [(hd.hasFDerivAt.smul_const (center κ t y - m)).fderiv,
    ContinuousLinearMap.smulRight_apply, kd, mul_smul]

lemma posterior_deriv (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x u : E n) :
    fderiv ℝ (mean μ κ t) x u = (ouVariance κ t)⁻¹ • covariance μ κ t x u := by
  let m := mean μ κ t x
  have hz : weighted μ κ t m x = 0 := by rw [weighted_eq h hk ht, show mean μ κ t x = m from rfl, sub_self, smul_zero]
  have hd : fderiv ℝ (weighted μ κ t m) x u = rho μ κ t x • fderiv ℝ (mean μ κ t) x u := by
    rw [show weighted μ κ t m = fun z => rho μ κ t z • (mean μ κ t z - m) from
      funext (weighted_eq h hk ht m),
      ((rho_diff h κ t x).hasFDerivAt.fun_smul
        ((mean_diff h hk ht x).hasFDerivAt.sub_const m)).fderiv]
    simp [m]
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  have hm : Continuous (center (n := n) κ t) := by unfold center; fun_prop
  let A := fun y => (kernel κ t x y * ⟪center κ t y - m,u⟫) • (center κ t y - m)
  let B := fun y => kernel κ t x y • (center κ t y - m)
  have ha : Continuous A := by unfold A; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have he (y : E n) : (kernel κ t x y * ⟪center κ t y - x,u⟫) • (center κ t y - m) =
      A y + ⟪m - x,u⟫ • B y := by
    unfold A B
    rw [smul_smul, ← add_smul]
    simp only [inner_sub_left]
    congr 1
    ring
  rw [weighted_deriv h] at hd
  simp_rw [he] at hd
  rw [integral_add (h.int ha) (h.int (show Continuous (fun y => ⟪m - x,u⟫ • B y) by fun_prop)), integral_smul,
    show (∫ y, B y ∂(μ : Measure (E n))) = 0 from hz, smul_zero, add_zero] at hd
  unfold covariance
  rw [smul_comm, ← inv_smul_smul₀ (rho_pos h hk ht x).ne' (fderiv ℝ (mean μ κ t) x u), ← hd]

def drift (κ t : ℝ) (x m : E n) :=
  (ouVariance κ t)⁻¹ • (x - m) - κ • x

lemma vel (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    velocity μ κ t x = drift κ t x (mean μ κ t x) := by
  have ha : gradient (fun z => Real.log (rho μ κ t z) + ouPotential κ z) x =
      gradient (fun z => Real.log (rho μ κ t z)) x + gradient (ouPotential κ) x := by
    apply ext_inner_right ℝ
    intro u
    rw [inner_add_left, inner_gradient_left, inner_gradient_left, inner_gradient_left,
      ((((rho_diff h κ t x).hasFDerivAt.log (rho_pos h hk ht x).ne').fun_add
        (((pot (n := n) κ).differentiable (by simp) x).hasFDerivAt))).fderiv]
    rw [((rho_diff h κ t x).hasFDerivAt.log (rho_pos h hk ht x).ne').fderiv]
    rfl
  rw [velocity, ha, score h hk ht, grad, drift]
  module

def rate (κ t : ℝ) (x y : E n) :=
  kernel κ t x y * ((ouVariance κ t)⁻¹ * ⟪x - center κ t y, drift κ t x (center κ t y)⟫ -
    n * ((ouVariance κ t)⁻¹ - κ))

lemma time_kernel (hk : 0 ≤ κ) (ht : 0 < t) (x y : E n) :
    HasDerivAt (fun s => kernel κ s x y) (rate κ t x y) t := by
  have p := vp hk ht
  have a : 2 * Real.pi * ouVariance κ t ≠ 0 := by positivity
  have d : HasDerivAt (fun s => center κ s y) ((-κ) • center κ t y) t := by
    unfold center
    convert (((hasDerivAt_id' t).const_mul (-κ)).exp.smul_const y) using 1
    rw [smul_smul, mul_comm, mul_one]
  have b := ((vd κ t).const_mul (2 * Real.pi)).rpow_const (p := -(n : ℝ) / 2) (.inl a)
  have e := (((d.const_sub x).norm_sq.neg).div ((vd κ t).const_mul 2) (by positivity)).exp
  convert b.mul e using 1
  · rfl
  rw [Real.rpow_sub_one a]
  unfold rate kernel drift
  have hx : ⟪x - center κ t y,x⟫ = ‖x - center κ t y‖ ^ 2 + ⟪x - center κ t y,center κ t y⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_add_right, sub_add_cancel]
  simp only [Pi.neg_apply, Pi.div_apply, inner_sub_right, real_inner_smul_right,
    inner_neg_right, real_inner_self_eq_norm_sq, hx]
  have := Real.pi_pos
  field_simp <;> ring

lemma time_rho (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    deriv (fun s => rho μ κ s x) t = ∫ y, rate κ t x y ∂(μ : Measure (E n)) := by
  let f := fun p : ℝ × E n => kernel κ p.1 x p.2
  have hf : ContDiffOn ℝ ∞ f (Ioi 0 ×ˢ univ) := by
    exact (smooth_kernel hk).comp (f := fun p : ℝ × E n => ((p.1,x),p.2))
      (by fun_prop) (fun p hp => ⟨⟨hp.1,trivial⟩,trivial⟩)
  refine ((int_dx h isOpen_Ioi hf ht).hasDerivAt.deriv).trans ?_
  rw [ContinuousLinearMap.integral_apply (h.int (slice_cont isOpen_Ioi (dx_smooth isOpen_Ioi hf) ht))]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (dx_has isOpen_Ioi hf ht y).hasDerivAt.unique (time_kernel hk ht x y))

def flux (κ t : ℝ) (x y : E n) := kernel κ t x y • drift κ t x (center κ t y)

lemma flux_smooth (κ t : ℝ) : ContDiffOn ℝ ∞
    (fun p : E n × E n => flux κ t p.1 p.2) (univ ×ˢ univ) :=
  (spatial κ t).smul (by unfold drift center; fun_prop)

lemma flux_eq (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    rho μ κ t x • velocity μ κ t x = ∫ y, flux κ t x y ∂(μ : Measure (E n)) := by
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  have hm : Continuous (center (n := n) κ t) := by unfold center; fun_prop
  have he (y : E n) : flux κ t x y =
      kernel κ t x y • drift κ t x (0 : E n) -
      (ouVariance κ t)⁻¹ • (kernel κ t x y • center κ t y) := by
    unfold flux drift
    module
  simp_rw [he]
  rw [integral_sub ((h.int hc).smul_const _) (h.int (show Continuous
    (fun y => (ouVariance κ t)⁻¹ • (kernel κ t x y • center κ t y)) by fun_prop)),
    integral_smul_const, integral_smul, vel h hk ht]
  change _ = rho μ κ t x • _ - _
  rw [show (∫ y, kernel κ t x y • center κ t y ∂(μ : Measure (E n))) =
    rho μ κ t x • mean μ κ t x from (smul_inv_smul₀ (rho_pos h hk ht x).ne' _).symm]
  unfold drift
  module

lemma dflux (κ t : ℝ) (x y u : E n) :
    fderiv ℝ (fun z => flux κ t z y) x u =
      (kernel κ t x y * ((ouVariance κ t)⁻¹ - κ)) • u +
      ((ouVariance κ t)⁻¹ * (kernel κ t x y * ⟪center κ t y - x,u⟫)) • drift κ t x (center κ t y) := by
  have d := (dx_has isOpen_univ (spatial κ t) (mem_univ x) y).differentiableAt
  have a := hasFDerivAt_id (𝕜 := ℝ) x
  have b := ((a.sub_const (center κ t y)).const_smul (ouVariance κ t)⁻¹).sub (a.const_smul κ)
  unfold flux drift
  erw [(d.hasFDerivAt.fun_smul b).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, kd,
    smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, id_eq]
  module

lemma div_flux (κ t : ℝ) (x y : E n) :
    (∑ i : Fin n, ⟪EuclideanSpace.basisFun (Fin n) ℝ i, fderiv ℝ (fun z => flux κ t z y) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)⟫) = -rate κ t x y := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he (i : Fin n) : ⟪e i,e i⟫ = 1 := by simp
  have hi (i : Fin n) :
      ⟪e i,fderiv ℝ (fun z => flux κ t z y) x (e i)⟫ =
      kernel κ t x y * ((ouVariance κ t)⁻¹ - κ) -
      ((ouVariance κ t)⁻¹ * kernel κ t x y) *
        (⟪x - center κ t y,e i⟫ * ⟪e i,drift κ t x (center κ t y)⟫) := by
    rw [dflux, inner_add_right, real_inner_smul_right, real_inner_smul_right, he,
      inner_sub_left, inner_sub_left]
    ring
  change (∑ i, ⟪e i, fderiv ℝ (fun z => flux κ t z y) x (e i)⟫) = _
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, e.sum_inner_mul_inner]
  simp [rate]
  <;> ring

lemma continuity_eq (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    deriv (fun s => rho μ κ s x) t +
      (∑ i : Fin n, ⟪fderiv ℝ (fun z => rho μ κ t z • velocity μ κ t z) x
        (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) = 0 := by
  let D := fun y => dx (fun p : E n × E n => flux κ t p.1 p.2) (x,y)
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hc : Continuous D :=
    slice_cont isOpen_univ (dx_smooth isOpen_univ (flux_smooth κ t)) (mem_univ x)
  have he (y : E n) : D y = fderiv ℝ (fun z => flux κ t z y) x :=
    (dx_has isOpen_univ (flux_smooth κ t) (mem_univ x) y).fderiv.symm
  have hf : fderiv ℝ (fun z => rho μ κ t z • velocity μ κ t z) x =
      ∫ y, D y ∂(μ : Measure (E n)) := by
    simp_rw [flux_eq h hk ht]
    exact (int_dx h isOpen_univ (flux_smooth κ t) (mem_univ x)).fderiv
  rw [time_rho h hk ht, hf]
  have hi (i : Fin n) : ⟪(∫ y, D y ∂(μ : Measure (E n))) (e i),e i⟫ =
      ∫ y, ⟪e i, D y (e i)⟫ ∂(μ : Measure (E n)) := by
    rw [real_inner_comm, ContinuousLinearMap.integral_apply (h.int hc),
      integral_inner (h.int (show Continuous (fun y => D y (e i)) by fun_prop))]
  simp_rw [show ∀ i, EuclideanSpace.single i (1 : ℝ) = e i from fun i => by simp [e]]
  change _ + (∑ i, ⟪(∫ y, D y ∂(μ : Measure (E n))) (e i),e i⟫) = _
  simp_rw [hi]
  rw [← integral_finsetSum _ (fun i _ => h.int (show Continuous (fun y => ⟪e i,D y (e i)⟫) by fun_prop))]
  simp_rw [he]
  have hd (y : E n) : (∑ i, ⟪e i, fderiv ℝ (fun z => flux κ t z y) x (e i)⟫) =
      -rate κ t x y := div_flux κ t x y
  simp_rw [hd, integral_neg, add_neg_cancel]

theorem regular : Regular := by
  intro n μ h κ hk
  exact ⟨smooth_rho h hk, fun t ht => ⟨density h hk ht, fun x =>
    ⟨rho_pos h hk ht x, score h hk ht x, mean_diff h hk ht x, posterior_deriv h hk ht x,
      continuity_eq h hk ht x⟩⟩⟩

section Bounds
variable {R B : ℝ}

lemma center_bound (hk : 0 ≤ κ) (ht : 0 < t) {y : E n} (hy : ‖y‖ ≤ R) :
    ‖center κ t y‖ ≤ R := by
  rw [center, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.le))).trans hy

lemma posterior_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) (f : E n → F)
    (hf : ∀ᵐ y ∂(μ : Measure (E n)), ‖f y‖ ≤ kernel κ t x y * B) :
    ‖(rho μ κ t x)⁻¹ • ∫ y, f y ∂(μ : Measure (E n))‖ ≤ B := by
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  have hp := rho_pos h hk ht x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact (norm_integral_le_of_norm_le ((h.int hc).mul_const B) hf).trans_eq (integral_mul_const B _)

lemma mean_bound (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) : ‖mean μ κ t x‖ ≤ R := by
  apply posterior_bound (μ := μ) ⟨R,hr,hR⟩ hk ht x
  filter_upwards [hR] with y hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (kernel_pos hk ht x y)]
  exact mul_le_mul_of_nonneg_left (center_bound hk ht hy) (kernel_pos hk ht x y).le

lemma mean_deriv_bound (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (hb : (ouVariance κ t)⁻¹ ≤ B) (x : E n) :
    ‖fderiv ℝ (mean μ κ t) x‖ ≤ B * (2 * R)^2 := by
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  have pq := inv_pos.mpr (vp hk ht)
  have pb := pq.trans_le hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [posterior_deriv h hk ht, norm_smul, Real.norm_eq_abs, abs_of_pos pq, mul_assoc]
  apply mul_le_mul hb _ (norm_nonneg _) pb.le
  apply posterior_bound h hk ht x
  filter_upwards [hR] with y hy
  have hm : ‖center κ t y - mean μ κ t x‖ ≤ 2 * R :=
    (norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add (center_bound hk ht hy) (mean_bound hR hr hk ht x))
  have hp := kernel_pos hk ht x y
  rw [norm_smul, norm_mul, Real.norm_eq_abs (kernel _ _ _ _), abs_of_pos hp]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg u))) hp.le)
      hm (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma vel_bounds (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (hb : (ouVariance κ t)⁻¹ ≤ B) (hκ : κ ≤ B) (x z : E n) :
    ‖velocity μ κ t x - velocity μ κ t z‖ ≤
      (B * (1 + B * (2 * R)^2) + B) * ‖x - z‖ := by
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  have pq := inv_pos.mpr (vp hk ht)
  have pb := pq.trans_le hb
  have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => mean_diff h hk ht y) (fun y _ => mean_deriv_bound hR hr hk ht hb y)
    (convex_univ : Convex ℝ (univ : Set (E n))) (mem_univ z) (mem_univ x)
  rw [vel h hk ht, vel h hk ht, drift, drift, sub_sub_sub_comm, ← smul_sub, ← smul_sub,
    sub_sub_sub_comm x]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pq, abs_of_nonneg hk]
  refine (add_le_add (mul_le_mul hb ((norm_sub_le ..).trans (add_le_add le_rfl hm))
    (norm_nonneg _) pb.le) (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))).trans_eq ?_
  ring

lemma drift_bound (hr : 0 ≤ R) (hk : 0 ≤ κ) (ht : 0 < t) (hb : (ouVariance κ t)⁻¹ ≤ B)
    (hκ : κ ≤ B) (x m : E n) (hm : ‖m‖ ≤ R) :
    ‖drift κ t x m‖ ≤ B * (‖x‖ + R) + B * ‖x‖ := by
  have pq := inv_pos.mpr (vp hk ht)
  unfold drift
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pq, abs_of_nonneg hk]
  exact add_le_add (mul_le_mul hb ((norm_sub_le ..).trans (add_le_add le_rfl hm))
    (norm_nonneg _) (pq.le.trans hb)) (mul_le_mul_of_nonneg_right hκ (norm_nonneg _))

lemma time_bound (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (hb : (ouVariance κ t)⁻¹ ≤ B) (hκ : κ ≤ B) (x : E n) :
    |deriv (fun s => rho μ κ s x) t| ≤ rho μ κ t x *
      (B * ((‖x‖ + R) * (B * (‖x‖ + R) + B * ‖x‖)) + n * (B + B)) := by
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  have pq := inv_pos.mpr (vp hk ht)
  have pb := pq.trans_le hb
  have hc : Continuous (kernel κ t x) := slice_cont isOpen_univ (spatial κ t) (mem_univ x)
  rw [time_rho h hk ht, ← Real.norm_eq_abs]
  unfold rho
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((h.int hc).mul_const _)
  filter_upwards [hR] with y hy
  have hm := center_bound hk ht hy
  rw [rate, norm_mul, Real.norm_eq_abs (kernel _ _ _ _), abs_of_pos (kernel_pos hk ht x y)]
  apply mul_le_mul_of_nonneg_left _ (kernel_pos hk ht x y).le
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (ouVariance κ t)⁻¹, abs_of_pos pq, Real.norm_natCast]
  refine add_le_add (mul_le_mul hb ((norm_inner_le_norm ..).trans ?_) (norm_nonneg _) pb.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact mul_le_mul ((norm_sub_le ..).trans (add_le_add le_rfl hm))
      (drift_bound hr hk ht hb hκ x _ hm) (norm_nonneg _) (by positivity)
  · refine (norm_sub_le ..).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos pq, abs_of_nonneg hk]
    exact add_le_add hb hκ

lemma drho (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    fderiv ℝ (rho μ κ t) x =
      rho μ κ t x • innerSL ℝ ((ouVariance κ t)⁻¹ • (mean μ κ t x - x)) := by
  rw [← score h hk ht]
  ext u
  rw [smul_apply, innerSL_apply_apply, inner_gradient_left,
    ((rho_diff h κ t x).hasFDerivAt.log (rho_pos h hk ht x).ne').fderiv,
    smul_apply, smul_inv_smul₀ (rho_pos h hk ht x).ne']

lemma spatial_bounds (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (hb : (ouVariance κ t)⁻¹ ≤ B) (x : E n) :
    ‖fderiv ℝ (rho μ κ t) x‖ ≤ rho μ κ t x * (B * (‖x‖ + R)) ∧
    ‖fderiv ℝ (fderiv ℝ (rho μ κ t)) x‖ ≤ rho μ κ t x * (B * (B * (2 * R)^2 + 1)) +
      rho μ κ t x * (B * (‖x‖ + R)) * (B * (‖x‖ + R)) := by
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  have pq := inv_pos.mpr (vp hk ht)
  have pb := pq.trans_le hb
  have hp := rho_pos h hk ht x
  let S := fun z => (ouVariance κ t)⁻¹ • (mean μ κ t z - z)
  have hs : ‖innerSL ℝ (S x)‖ ≤ B * (‖x‖ + R) := by
    unfold S
    rw [innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_of_pos pq]
    exact mul_le_mul hb ((norm_sub_le ..).trans (by rw [add_comm]; exact add_le_add le_rfl (mean_bound hR hr hk ht x)))
      (norm_nonneg _) pb.le
  have hf : ‖fderiv ℝ (rho μ κ t) x‖ ≤ rho μ κ t x * (B * (‖x‖ + R)) := by
    rw [drho h hk ht, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hs hp.le
  refine ⟨hf, ?_⟩
  have hd := (((mean_diff h hk ht x).hasFDerivAt.sub (hasFDerivAt_id x)).const_smul
    (ouVariance κ t)⁻¹)
  have hd' := (innerSL ℝ (E := E n)).hasFDerivAt.comp x hd
  rw [show fderiv ℝ (rho μ κ t) = fun z => rho μ κ t z • innerSL ℝ (S z) from
    funext (drho h hk ht)]
  erw [((rho_diff h κ t x).hasFDerivAt.fun_smul hd').fderiv]
  refine (norm_add_le (E := E n →L[ℝ] E n →L[ℝ] ℝ) _ _).trans (add_le_add ?_ ?_)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
    erw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_of_pos pq, mul_assoc (rho μ κ t x)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul hb ((norm_sub_le ..).trans (add_le_add
      (ContinuousLinearMap.le_of_opNorm_le _ (mean_deriv_bound hR hr hk ht hb x) u) le_rfl))
      (norm_nonneg _) pb.le
  · exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
      exact mul_le_mul (ContinuousLinearMap.le_of_opNorm_le _ hf u) hs (norm_nonneg _) (by positivity))

def pref (n : ℕ) (κ t : ℝ) := (2 * Real.pi * ouVariance κ t) ^ (-(n : ℝ) / 2)

lemma coeff (n : ℕ) (hk : 0 ≤ κ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ κ ≤ B ∧ ∀ t ∈ Icc a b,
      c ≤ pref n κ t ∧ pref n κ t ≤ B ∧ 4 * c ≤ (ouVariance κ t)⁻¹ ∧ (ouVariance κ t)⁻¹ ≤ B := by
  have pos (s) (hs : s ∈ Icc a b) := vp hk (ha.trans_le hs.1)
  have pp (s) (hs : s ∈ Icc a b) : 0 < pref n κ s := by
    have := pos s hs
    unfold pref
    positivity
  have cp : ContinuousOn (pref n κ) (Icc a b) := by
    unfold pref
    apply ContinuousOn.rpow_const
    · exact (continuous_const.mul (vc κ)).continuousOn
    · intro s hs
      left
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pos s hs))
  have cq : ContinuousOn (fun s => (ouVariance κ s)⁻¹) (Icc a b) :=
    (vc κ).continuousOn.inv₀ (fun s hs => (pos s hs).ne')
  obtain ⟨u,hu,hU⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) cp
  obtain ⟨v,hv,hV⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) cq
  obtain ⟨w,hw,hW⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cp
  obtain ⟨z,hz,hZ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) cq
  have py := inv_pos.mpr (pos v hv)
  have pw := pp w hw
  have pz := inv_pos.mpr (pos z hz)
  refine ⟨min (pref n κ u) ((ouVariance κ v)⁻¹ / 4), κ + pref n κ w + (ouVariance κ z)⁻¹,
    lt_min (pp u hu) (by positivity), by positivity, by linarith, ?_⟩
  intro s hs
  have HV : (ouVariance κ v)⁻¹ ≤ (ouVariance κ s)⁻¹ := hV hs
  have HZ : (ouVariance κ s)⁻¹ ≤ (ouVariance κ z)⁻¹ := hZ hs
  exact ⟨(min_le_left ..).trans (hU hs), (hW hs).trans (by linarith),
    by linarith [min_le_right (pref n κ u) ((ouVariance κ v)⁻¹ / 4)], by linarith⟩

lemma tails {c C : ℝ} (hR : ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R) (hr : 0 ≤ R)
    (hk : 0 ≤ κ) (ht : 0 < t) (hc : 0 < c) (pb : 0 < B)
    (h1 : c ≤ pref n κ t) (h2 : pref n κ t ≤ B)
    (h3 : 4 * c ≤ (ouVariance κ t)⁻¹) (h4 : (ouVariance κ t)⁻¹ ≤ B)
    (hC : B * (1 + R^2) ≤ C) (x : E n) :
    c * Real.exp (-C * (1 + ‖x‖ ^ 2)) ≤ rho μ κ t x ∧
    rho μ κ t x ≤ B * Real.exp (B * R^2 / 2) * Real.exp (-c * ‖x‖^2) := by
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  have hi := h.int (slice_cont isOpen_univ (spatial κ t) (mem_univ x))
  have H (y : E n) (hy : ‖y‖ ≤ R) :
      -C * (1 + ‖x‖ ^ 2) ≤ -‖x - center κ t y‖ ^ 2 / (2 * ouVariance κ t) ∧
      -‖x - center κ t y‖ ^ 2 / (2 * ouVariance κ t) ≤ B * R^2 / 2 + -c * ‖x‖^2 := by
    have hm := center_bound hk ht hy
    let d := ‖x - center κ t y‖
    have hd : 0 ≤ d := norm_nonneg _
    have hd1 : d ≤ ‖x‖ + R := (norm_sub_le ..).trans (add_le_add le_rfl hm)
    have hd2 : ‖x‖ ≤ d + R := by
      simpa [d] using (norm_add_le (x - center κ t y) (center κ t y)).trans (add_le_add le_rfl hm)
    have h5 : d^2 ≤ 2 * (1 + R^2) * (1 + ‖x‖ ^ 2) := by
      nlinarith [pow_le_pow_left₀ hd hd1 2, sq_nonneg (‖x‖ - R), sq_nonneg (R * ‖x‖)]
    have h6 : ‖x‖ ^ 2 ≤ 2 * d^2 + 2 * R^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg x) hd2 2, sq_nonneg (d - R)]
    rw [show -‖x - center κ t y‖ ^ 2 / (2 * ouVariance κ t) =
      -(ouVariance κ t)⁻¹ * d^2 / 2 by unfold d; ring]
    constructor
    · linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg d), mul_le_mul_of_nonneg_left h5 pb.le,
        mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 + ‖x‖^2 by positivity)]
    · linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg d), mul_le_mul_of_nonneg_left h6 hc.le,
        mul_le_mul_of_nonneg_right (h3.trans h4) (sq_nonneg R)]
  constructor
  · refine le_trans (le_of_eq (by simp : c * Real.exp (-C * (1 + ‖x‖ ^ 2)) =
        ∫ _y, c * Real.exp (-C * (1 + ‖x‖ ^ 2)) ∂(μ : Measure (E n)))) ?_
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [hR] with y hy
    exact mul_le_mul h1 (Real.exp_le_exp.mpr (H y hy).1) (by positivity) (hc.le.trans h1)
  · rw [mul_assoc, ← Real.exp_add]
    refine (integral_mono_ae hi (integrable_const (B * Real.exp (B * R^2 / 2 + -c * ‖x‖^2))) ?_).trans_eq (by simp)
    filter_upwards [hR] with y hy
    exact mul_le_mul h2 (Real.exp_le_exp.mpr (H y hy).2) (by positivity) pb.le

def polyBound (B R : ℝ) (n : ℕ) :=
  (1 + B*R + B*(B*(2*R)^2 + 1) + 2*B^2*R^2 + 2*n*B) + (B + 5*B^2*R) + 3*B^2

lemma collect_bounds (n : ℕ) {r s u v w : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (pb : 0 < B) (pR : 0 ≤ R)
    (hu : u ≤ s * (B * (r + R)))
    (hv : v ≤ s * (B * (B * (2 * R)^2 + 1)) + s * (B * (r + R)) * (B * (r + R)))
    (hw : w ≤ s * (B * ((r + R) * (B * (r + R) + B * r)) + n * (B + B))) :
    s + u + v + w ≤ s * (polyBound B R n * (1 + r^2)) := by
  let A := 1 + B*R + B*(B*(2*R)^2 + 1) + 2*B^2*R^2 + 2*n*B
  let D := B + 5*B^2*R
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine (add_le_add (add_le_add (add_le_add le_rfl hu) hv) hw).trans ?_
  calc
    _ = s * (A * 1 + D * r + 3*B^2*r^2) := by unfold A D; ring
    _ ≤ s * (A * (1+r^2) + D * (1+r^2) + 3*B^2*(1+r^2)) := by
      gcongr <;> nlinarith [sq_nonneg (r-1)]
    _ = _ := by unfold A D polyBound; ring

theorem estimates : Estimates := by
  intro n μ h κ hk a b ha hab
  obtain ⟨R, hr, hR⟩ := h
  have h : BoundedLaw μ := ⟨R,hr,hR⟩
  obtain ⟨c,B,hc,pb,hκ,hts⟩ := coeff n hk ha hab
  let L := B * (1 + B * (2 * R)^2) + B
  let G := B * (R + 2)
  let P := B * Real.exp (B * R^2 / 2) * polyBound B R n
  let C := B * (1 + R^2) + R + L + G + P
  have hL : 0 < L := by unfold L; positivity
  have hG : 0 < G := by unfold G; positivity
  have hP : 0 < P := by unfold P polyBound; positivity
  have hB : 0 < B * (1 + R^2) := by positivity
  refine ⟨c,C,hc,by unfold C; positivity,?_⟩
  intro t ht x
  have pt := ha.trans_le ht.1
  obtain ⟨h1,h2,h3,h4⟩ := hts t ht
  obtain ⟨low,high⟩ := tails (C := C) hR hr hk pt hc pb h1 h2 h3 h4 (by unfold C; linarith) x
  have hm := mean_bound hR hr hk pt x
  refine ⟨low,?_,hm.trans (by unfold C; linarith),?_,?_⟩
  · obtain ⟨hu,hv⟩ := spatial_bounds hR hr hk pt h4 x
    have hw := time_bound hR hr hk pt h4 hκ x
    refine (collect_bounds n (norm_nonneg x) (rho_pos h hk pt x).le pb hr hu hv hw).trans ?_
    have hp : 0 ≤ polyBound B R n := by unfold polyBound; positivity
    refine (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ polyBound B R n * (1 + ‖x‖ ^ 2))).trans ?_
    calc
      _ = P * (1 + ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2) := by unfold P; ring
      _ ≤ _ := by gcongr; unfold C; linarith
  · rw [vel h hk pt]
    refine (drift_bound hr hk pt h4 hκ x _ hm).trans ?_
    calc
      _ ≤ G * (1 + ‖x‖) := by
        unfold G
        nlinarith [show 0 ≤ B * R * ‖x‖ by positivity]
      _ ≤ _ := by gcongr; unfold C; linarith
  · intro z
    exact (vel_bounds hR hr hk pt h4 hκ x z).trans
      (mul_le_mul_of_nonneg_right (show L ≤ C by unfold C; linarith) (norm_nonneg _))

end Bounds
end A056.OT.Mixture
