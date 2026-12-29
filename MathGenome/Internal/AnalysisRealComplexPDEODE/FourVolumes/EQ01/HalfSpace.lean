import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HalfSpace
import MathGenome.Internal.LinearPDE.P201.Elliptic.HalfSpaceLift
import MathGenome.Internal.LinearPDE.P201.Potential.MeanValues
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter P201 Metric Set
open P201Specs.Elliptic.HalfSpaceLift
open P201.Elliptic.HalfSpaceLift hiding poissonKernel poissonIntegral poissonConstant harmonicLift
open scoped Topology
open private P201.omega_eq_sphereArea from MathGenome.Internal.LinearPDE.P201.Potential.Fundamental
namespace FourVolumes.EQ01.HalfSpace
open Spec
variable {m : ℕ}

lemma normalization (hm : 1 ≤ m) : poissonConstant m = 2 / omega (m+1) := by
  rw [constant_eq, P201.omega_eq_sphereArea (by omega)]
  unfold P102.Specs.U3.Riesz.constantValue ExpandedFA.PartIV.LaplaceFundamental.sphereArea
  rw [Measure.toSphere_real_apply_univ, Measure.real, InnerProductSpace.volume_ball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    ENNReal.ofReal_one, one_pow, one_mul]
  have hg := Real.Gamma_pos_of_pos (show 0 < ((m : ℝ) + 1) / 2 by positivity)
  rw [Real.Gamma_add_one (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have he : Real.sqrt Real.pi ^ (m+1) = Real.pi ^ (((m : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le] 
    push_cast
    ring_nf
  rw [he]
  field_simp

lemma density_eq (hm : 1 ≤ m) (p : Space (m+1)) (y : Space m) :
    density p y = poissonKernel m (height p) (horizontal p - y) := by
  unfold density poissonKernel
  rw [normalization hm, neg_div, Real.rpow_neg (by positivity), add_comm (height p ^ 2)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem mass : Spec.mass := by
  intro m hm p hp
  have ht : 0 < height p := hp
  have h : (∫ y, density p y) = 1 := by
    simp_rw [density_eq hm]
    rw [integral_sub_left_eq_self, kernel_mass m ht]
  exact ⟨fun y => by rw [density_eq hm]; exact kernel_pos m ht _,
    by by_contra hn; exact one_ne_zero (h.symm.trans (integral_undef hn)), h⟩

lemma extension_eq (hm : 1 ≤ m) (g : Space m → ℝ) (p : Space (m+1)) :
    extension g p = poissonIntegral g (height p) (horizontal p) := by
  unfold extension poissonIntegral
  rw [← integral_sub_left_eq_self (fun y => density p y * g y) volume (horizontal p)]
  simp only [density_eq hm, sub_sub_cancel]


private lemma distance_formula (x y : Space m) (h t : ℝ) :
    ‖point y t - point x h‖ = Real.sqrt (‖x - y‖ ^ 2 + (t - h) ^ 2) := by
  have hh : horizontal (point y t - point x h) = y - x := by
    change horizontal (point y t) - horizontal (point x h) = _
    simp
  have ht : height (point y t - point x h) = t - h := by
    change height (point y t) - height (point x h) = _
    simp
  rw [← Real.sqrt_sq (norm_nonneg (point y t - point x h)), norm_sq_horizontal_height,
    hh, ht, norm_sub_rev y x, add_comm]

private lemma pole (x y : Space m) (h : ℝ) (hn : h ≠ 0) :
    let r := Real.sqrt (‖x - y‖ ^ 2 + h ^ 2)
    HasDerivAt (fun t => fundamentalKernel (m+1) (point y t - point x h))
      (h / (omega (m+1) * r ^ (m+1))) 0 := by
  intro r
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hd := ((((hasDerivAt_id' (0 : ℝ)).sub_const h).pow 2).const_add
    (‖x - y‖ ^ 2)).sqrt (by simp; positivity)
  simp only [Pi.pow_apply, zero_sub, neg_sq, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  have hf0 := (fundamentalFlux (m+1) (by omega) r hr).1
  have e : r = Real.sqrt (‖x - y‖ ^ 2 + (0 - h) ^ 2) := by simp [r]
  rw [e] at hf0
  have hf := hf0.comp (0 : ℝ) hd
  simp only [zero_sub, neg_sq] at hf
  simp only [fundamentalKernel, P201Specs.fundamentalKernel, distance_formula]
  convert hf using 1
  · rfl
  · rw [pow_succ r]
    simp only [P201.omega, Nat.add_sub_cancel, r, div_eq_mul_inv, mul_inv_rev]
    ring

theorem reflection : Spec.reflection := by
  intro m hm x h hh y G
  constructor
  · simp [G, fundamentalKernel, P201Specs.fundamentalKernel, distance_formula]
  · have hd := (pole x y h hh.ne').sub (pole x y (-h) (neg_ne_zero.mpr hh.ne'))
    simp only [neg_sq] at hd
    have he : Real.sqrt (‖x - y‖ ^ 2 + h ^ 2) ^ (m+1) =
        (‖x - y‖ ^ 2 + h ^ 2) ^ (((m : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
      push_cast
      ring_nf
    rw [he] at hd
    convert hd using 1
    rw [density, horizontal_point, height_point]
    ring

variable (g : BoundedContinuousFunction (Space m) ℝ)

private def scaled (p : Space (m+1)) : ℝ :=
  ∫ z, poissonKernel m 1 z * g (horizontal p - height p • z)

private lemma scaled_eq (hm : 1 ≤ m) (p : Space (m+1)) (hp : p ∈ openHalfSpace m) :
    extension g p = scaled g p := by
  have ht : 0 < height p := hp
  rw [extension_eq hm]
  unfold poissonIntegral scaled
  simp_rw [kernel_scaling m ht, mul_assoc]
  rw [integral_const_mul]
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space m))
    (fun z => poissonKernel m 1 z * g (horizontal p - height p • z)) (height p)⁻¹
      (hR := inv_nonneg.mpr ht.le)
  simp only [smul_inv_smul₀ ht.ne', finrank_euclideanSpace, Fintype.card_fin,
    inv_pow, inv_inv, smul_eq_mul] at he
  rw [he, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]

private lemma scaled_continuous : Continuous (scaled g) := by
  have hk := kernel_integrable m (show (0:ℝ) < 1 by norm_num)
  apply continuous_of_dominated (bound := fun z => poissonKernel m 1 z * ‖g‖)
    _ _ (hk.mul_const ‖g‖)
  · filter_upwards [] with z
    exact continuous_const.mul (g.continuous.comp ((horizontal_contDiff m).continuous.sub
      ((height_contDiff m).continuous.smul continuous_const)))
  · intro p
    have hcont : Continuous (fun z : Space m => horizontal p - height p • z) := by fun_prop
    exact hk.aestronglyMeasurable.mul (g.continuous.comp hcont).aestronglyMeasurable
  · intro p
    filter_upwards [] with z
    have hz := kernel_pos m (show (0:ℝ) < 1 by norm_num) z
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hz.le

private lemma integrand (hm : 1 ≤ m) (p : Space (m+1)) (hp : p ∈ openHalfSpace m) :
    Integrable (fun y => density p y * g y) volume := by
  exact (mass hm p hp).2.1.mul_bdd g.continuous.aestronglyMeasurable
    (.of_forall g.norm_coe_le_norm)

private def upper (m : ℕ) : Domain (m+1) :=
  ⟨openHalfSpace m, isOpen_openHalfSpace m⟩

private lemma kernel_mean (hm : 1 ≤ m) (a : Space (m+1)) (r : ℝ) (hr : 0 < r)
    (hb : closedBall a r ⊆ openHalfSpace m) (y : Space m) :
    density a y = ballAverage (fun p => density p y) a r := by
  let b := point y 0
  let K := fun p : Space (m+1) => poissonKernel m (height p) (horizontal p)
  have hk : MeanValues.IsHarmonic (upper m) K :=
    ⟨(kernel_contDiff m).of_le (by simp), kernel_harmonic m⟩
  have he (p : Space (m+1)) : density p y = K (p - b) := by
    rw [density_eq hm]
    change _ = poissonKernel m (height p - height (point y 0)) (horizontal p - horizontal (point y 0))
    simp
  have hb' : closedBall (a - b) r ⊆ openHalfSpace m := by
    intro p hp
    have hx : p + b ∈ closedBall a r := by
      rw [mem_closedBall, ← dist_sub_right _ _ b, add_sub_cancel_right]
      exact hp
    have h : 0 < height p + height (point y 0) := hb hx
    simpa [openHalfSpace] using h
  have hmean := (MeanValues.mean_values (by omega) (upper m) K hk (a-b) r hr hb').2
  have hset : (fun x => x - b) ⁻¹' ball (a-b) r = ball a r := by
    ext x
    simp [mem_ball]
  have hi := (measurePreserving_sub_right volume b).setIntegral_preimage_emb
    (MeasurableEquiv.subRight b).measurableEmbedding K (ball (a-b) r)
  rw [hset] at hi
  simp_rw [he]
  unfold ballAverage P201Specs.ballAverage at *
  rw [hi, Measure.real, Measure.addHaar_ball_center]
  rw [Measure.real, Measure.addHaar_ball_center] at hmean
  exact hmean

private lemma joint (hm : 1 ≤ m) (a : Space (m+1)) (r : ℝ)
    (hb : closedBall a r ⊆ openHalfSpace m) :
    Integrable (Function.uncurry (fun p y => density p y * g y))
      ((volume.restrict (ball a r)).prod volume) := by
  have hH := (horizontal_contDiff m).continuous.measurable
  have ht := (height_contDiff m).continuous.measurable
  have hg := g.continuous.measurable
  have hmbl : Measurable (Function.uncurry (fun p y => density p y * g y)) := by
    unfold Function.uncurry density
    fun_prop
  have ha : ∀ᵐ p ∂volume.restrict (ball a r), p ∈ openHalfSpace m :=
    (ae_restrict_mem measurableSet_ball).mono fun _ h => hb (ball_subset_closedBall h)
  apply (integrable_prod_iff hmbl.aestronglyMeasurable).mpr
  refine ⟨ha.mono fun p hp => integrand g hm p hp, ?_⟩
  have : IsFiniteMeasure (volume.restrict (ball a r)) :=
    ⟨by simpa using (measure_ball_lt_top (μ := volume) (x := a) (r := r))⟩
  apply (integrable_const ‖g‖).mono' hmbl.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards [ha] with p hp
  change ‖∫ y, ‖density p y * g y‖‖ ≤ ‖g‖
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  calc
    _ ≤ ∫ y, density p y * ‖g‖ := by
      apply integral_mono (integrand g hm p hp).norm ((mass hm p hp).2.1.mul_const _)
      intro y
      have hy := (mass hm p hp).1 y
      change ‖density p y * g y‖ ≤ density p y * ‖g‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hy]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) hy.le
    _ = _ := by rw [integral_mul_const, (mass hm p hp).2.2, one_mul]

private lemma extension_mean (hm : 1 ≤ m) :
    MeanValues.HasBallMeanValue (upper m) (extension g) := by
  intro a r hr hb
  unfold extension P201Specs.ballAverage
  rw [integral_integral_swap (joint g hm a r hb), smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [integral_mul_const, ← mul_assoc]
  exact congrArg (· * g y) (kernel_mean hm a r hr hb y)

theorem dirichlet : Spec.dirichlet := by
  intro m hm g
  have hc : ContinuousOn (extension g) (openHalfSpace m) :=
    (scaled_continuous g).continuousOn.congr (scaled_eq g hm)
  have hh := (MeanValues.ball_converse (by omega) (upper m) (extension g)
    hc (extension_mean g hm)).2
  refine ⟨fun p hp => ⟨integrand g hm p hp, ?_⟩, hh.1, hh.2, ?_⟩
  · rw [extension_eq hm]
    exact poisson_sup_bound g g.norm_coe_le_norm hp _
  · intro a
    have hb : scaled g (point a 0) = g a := by
      simp only [scaled, horizontal_point, height_point, zero_smul, sub_zero]
      rw [integral_mul_const, kernel_mass m zero_lt_one, one_mul]
    have ht := (scaled_continuous g).continuousWithinAt
      (x := point a 0) (s := openHalfSpace m)
    rw [ContinuousWithinAt, hb] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun p hp => (scaled_eq g hm p hp).symm)

end FourVolumes.EQ01.HalfSpace
