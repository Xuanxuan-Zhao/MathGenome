import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.OUFlow
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianByParts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.CovarianceLaw
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
private abbrev a (t : ℝ) := Real.exp (-t)
private abbrev s (t : ℝ) := Real.sqrt (1 - a t ^ 2)
private abbrev z (t : ℝ) (x g : E n) := a t • x + s t • g

private lemma sq_lt {t : ℝ} (ht : 0 < t) : a t ^ 2 < 1 := by
  rw [a, sq, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith

theorem ouFlow_invariant : Specs.ouInvariant := by
  intro n t ht h hh hb
  obtain ⟨C,hC⟩ := hb
  let Z : E n × E n → E n := fun p => z t p.1 p.2
  have hm : Continuous Z := by unfold Z z; fun_prop
  have law : ((stdGaussian (E n)).prod (stdGaussian (E n))).map Z = (stdGaussian (E n)) := by
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_apply, integral_map hm.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    trans charFun (stdGaussian (E n)) (a t • u) * charFun (stdGaussian (E n)) (s t • u)
    · rw [charFun_apply, charFun_apply, ← integral_prod_mul]
      apply integral_congr_ae
      filter_upwards with p
      simp only [Z, z, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    have he : a t ^ 2 + s t ^ 2 = 1 := by
      have ha : a t ^ 2 ≤ 1 := by
        rw [a, sq, ← Real.exp_add, Real.exp_le_one_iff]
        linarith
      rw [s, Real.sq_sqrt (sub_nonneg.mpr ha)]
      ring
    rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    simp only [norm_smul, Real.norm_eq_abs, Complex.ofReal_mul, mul_pow,
      ← Complex.ofReal_pow, sq_abs]
    have hc : (a t : ℂ)^2 + (s t : ℂ)^2 = 1 := by exact_mod_cast he
    push_cast at hc ⊢
    linear_combination - (‖u‖ : ℂ)^2 / 2 * hc
  have hi : Integrable (fun p => h (Z p)) ((stdGaussian (E n)).prod (stdGaussian (E n))) :=
    Integrable.of_bound (hh.comp hm).aestronglyMeasurable C (.of_forall fun _ => hC _)
  exact (integral_prod _ hi).symm.trans ((integral_map hm.aemeasurable
    hh.aestronglyMeasurable).symm.trans (by rw [law]))

theorem ouFlow_bounds : Specs.ouBounds := by
  intro n t h hh l u b x
  have hi : Integrable (fun g => h (z t x g)) (stdGaussian (E n)) := by
    refine Integrable.of_bound (hh.comp (show Continuous (z t x) by unfold z; fun_prop)).aestronglyMeasurable
      (max (-l) u) (.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le.mp (le_max_left (-l) u)) (b _).1, (b _).2.trans (le_max_right _ _)⟩
  constructor
  · simpa [ouFlow,z,a,s] using integral_mono (integrable_const l) hi (fun g => (b _).1)
  · simpa [ouFlow,z,a,s] using integral_mono hi (integrable_const u) (fun g => (b _).2)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [NormedSpace ℝ F] in
private lemma ouInt (t : ℝ) (x : E n) {h : E n → F} (hh : Continuous h)
    {C : ℝ} (hb : ∀ x, ‖h x‖ ≤ C) : Integrable (fun g => h (z t x g)) (stdGaussian (E n)) :=
  Integrable.of_bound (hh.comp (show Continuous (z t x) by unfold z; fun_prop)).aestronglyMeasurable
    C (.of_forall fun _ => hb _)

private lemma ouCont (t : ℝ) {h : E n → F} (hh : Continuous h)
    {C : ℝ} (hb : ∀ x, ‖h x‖ ≤ C) : Continuous (ouFlow t h) := by
  exact continuous_of_dominated (F := fun x g => h (z t x g))
    (fun x => (ouInt t x hh hb).aestronglyMeasurable)
    (fun _ => .of_forall fun _ => hb _) (integrable_const C)
    (.of_forall fun g => hh.comp (show Continuous (fun x => z t x g) by unfold z; fun_prop))

private lemma ouD (t : ℝ) {h : E n → F} (hh : ContDiff ℝ 1 h)
    {C : ℝ} (hb : ∀ x, ‖h x‖ ≤ C) (hd : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (x : E n) :
    HasFDerivAt (ouFlow t h) (a t • ouFlow t (fderiv ℝ h) x) x := by
  unfold ouFlow
  rw [← integral_smul]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y g => h (z t y g)) (F' := fun y g => a t • fderiv ℝ h (z t y g))
    univ_mem (.of_forall fun y => (ouInt t y hh.continuous hb).aestronglyMeasurable)
    (ouInt t x hh.continuous hb)
    ((ouInt t x (hh.continuous_fderiv one_ne_zero) hd).aestronglyMeasurable.const_smul (a t))
    (.of_forall fun g y _ => ?_) (integrable_const (‖a t‖ * C))
    (.of_forall fun g y _ => ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  · have hz := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (a t)).add_const (s t • g)
    exact ((hh.differentiable one_ne_zero (z t y g)).hasFDerivAt.comp y hz).congr_fderiv
      (by ext v; simp)
end

theorem ouFlow_spatial : Specs.ouSpatial := by
  intro n t h hh C b d dd
  have h1 := hh.of_le (show 1 ≤ 2 by norm_num)
  have h2 := hh.fderiv_right (m := 1) (by norm_num)
  have D := ouD t h1 b d
  have DD := ouD t h2 d dd
  have e : fderiv ℝ (ouFlow t h) = a t • ouFlow t (fderiv ℝ h) :=
    funext fun x => (D x).fderiv
  have ee : fderiv ℝ (fderiv ℝ (ouFlow t h)) = a t ^ 2 • ouFlow t (fderiv ℝ (fderiv ℝ h)) := by
    rw [e]
    funext x
    rw [fderiv_const_smul (DD x).differentiableAt, (DD x).fderiv, smul_smul, sq]
    rfl
  refine ⟨?_, e, ee⟩
  apply (contDiff_succ_iff_fderiv (n := 1)).mpr
  refine ⟨fun x => (D x).differentiableAt, by simp, contDiff_one_iff_fderiv.mpr ⟨?_, ?_⟩⟩
  · rw [e]; exact fun x => ((DD x).const_smul _).differentiableAt
  · rw [ee]; exact continuous_const.smul (ouCont t (h2.continuous_fderiv one_ne_zero) dd)

private abbrev q (t : ℝ) := a t ^ 2 / s t
private abbrev vel (t : ℝ) (x g : E n) := -a t • x + q t • g

private lemma s_pos {t : ℝ} (ht : 0 < t) : 0 < s t :=
  Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt ht))

private lemma z_deriv {t : ℝ} (ht : 0 < t) (x g : E n) :
    HasDerivAt (fun r => z r x g) (vel t x g) t := by
  have ha : HasDerivAt a (-a t) t := by
    simpa [a] using (hasDerivAt_id' t).neg.exp
  have hs : HasDerivAt s (q t) t := by
    have hd := ((ha.pow 2).const_sub 1).sqrt (sub_pos.mpr (sq_lt ht)).ne'
    convert hd using 1
    unfold q s
    simp only [Pi.pow_apply]
    ring
  exact (ha.smul_const x).add (hs.smul_const g)

private lemma timeDiff {t : ℝ} (ht : 0 < t) {h : E n → ℝ} (hh : ContDiff ℝ 1 h)
    {C : ℝ} (b : ∀ x, ‖h x‖ ≤ C) (d : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (x : E n) :
    HasDerivAt (fun r => ouFlow r h x)
      (∫ g, fderiv ℝ h (z t x g) (vel t x g) ∂stdGaussian (E n)) t := by
  have ha : Continuous a := by unfold a; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hq : ContinuousAt q t := (ha.continuousAt.pow 2).div hs.continuousAt (s_pos ht).ne'
  let U := {r | 0 < r ∧ ‖a r‖ < ‖a t‖ + 1 ∧ ‖q r‖ < ‖q t‖ + 1}
  have hu : U ∈ 𝓝 t := inter_mem (lt_mem_nhds ht) (inter_mem
    (ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)))
    (hq.norm.eventually (gt_mem_nhds (lt_add_one _))))
  have hi := (centeredGaussian_moments (stdGaussian_centered n)).2.1.norm
  have hC := (norm_nonneg _).trans (b 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r g => h (z r x g)) (F' := fun r g => fderiv ℝ h (z r x g) (vel r x g))
    hu (.of_forall fun r => (ouInt r x hh.continuous b).aestronglyMeasurable)
    (ouInt t x hh.continuous b) (Continuous.aestronglyMeasurable ?_)
    (.of_forall fun g r hr => ?_)
    (((integrable_const ((‖a t‖ + 1) * ‖x‖)).add (hi.const_mul (‖q t‖ + 1))).const_mul C)
    (.of_forall fun g r hr => ?_)).2
  · exact ((hh.continuous_fderiv one_ne_zero).comp
      (show Continuous (z t x) by unfold z; fun_prop)).clm_apply (by unfold vel; fun_prop)
  · refine ((fderiv ℝ h _).le_opNorm _).trans (mul_le_mul (d _) ?_ (norm_nonneg _) hC)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right hr.2.1.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hr.2.2.le (norm_nonneg _))
  · exact (hh.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (z_deriv hr.1 x g)

private abbrev e (i : Fin n) : E n := EuclideanSpace.single i 1

private lemma expandD (L : E n →L[ℝ] ℝ) (v : E n) :
    L v = ∑ i, v i * L (e i) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v)
  simpa [e] using h.symm

private lemma coord2 {h : E n → ℝ} (hh : ContDiff ℝ 2 h) (x : E n) (i j : Fin n) :
    coordD j (coordD i h) x = fderiv ℝ (fderiv ℝ h) x (e j) (e i) := by
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (fun y => fderiv ℝ h y (e i)) x (e j) = _
  rw [(hd.clm_apply (hasFDerivAt_const (e i) x)).fderiv]
  simp

private lemma ibpData (t : ℝ) (x : E n) {h : E n → ℝ} (hh : ContDiff ℝ 2 h)
    {C : ℝ} (d : ∀ x, ‖fderiv ℝ h x‖ ≤ C) (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C)
    (i : Fin n) :
    Integrable (fun g : E n => g i * coordD i h (z t x g)) (stdGaussian (E n)) ∧
    (∫ g : E n, g i * coordD i h (z t x g) ∂stdGaussian (E n)) =
      s t * ouFlow t (coordD i (coordD i h)) x := by
  let φ := fun g => coordD i h (z t x g)
  have hi : ContDiff ℝ 1 (coordD i h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hp : ContDiff ℝ 1 φ := hi.comp (show ContDiff ℝ 1 (z t x) by unfold z; fun_prop)
  have he (j : Fin n) (g : E n) :
      coordD j φ g = s t * coordD j (coordD i h) (z t x g) := by
    have hz := ((hasFDerivAt_id (𝕜 := ℝ) g).const_smul (s t)).const_add (a t • x)
    have H : HasFDerivAt φ _ g :=
      (hi.differentiable one_ne_zero (z t x g)).hasFDerivAt.comp g hz
    unfold coordD
    rw [H.fderiv]
    simp
    exact Or.inl rfl
  have hc := (norm_nonneg _).trans (d 0)
  have hg : expGrowthOne φ := by
    refine ⟨⟨C,0,hc,le_rfl,fun g => ?_⟩, fun j => ⟨‖s t‖ * C,0,by positivity,le_rfl,fun g => ?_⟩⟩
    · rw [zero_mul, Real.exp_zero, mul_one, ← Real.norm_eq_abs]
      exact ((fderiv ℝ h (z t x g)).le_opNorm (e i)).trans (by simpa [e] using d (z t x g))
    · rw [he, coord2 hh, zero_mul, Real.exp_zero, mul_one, ← Real.norm_eq_abs, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      let L := fderiv ℝ (fderiv ℝ h) (z t x g)
      refine ((L (e j)).le_opNorm (e i)).trans ?_
      rw [show ‖e i‖ = 1 by simp [e], mul_one]
      exact (L.le_opNorm (e j)).trans (by simpa [e,L] using dd (z t x g))
  have hn := expGrowth_normalConditions φ hp hg i
  refine ⟨hn.1, (gaussianByParts i φ hp hn).trans ?_⟩
  simp_rw [he]
  rw [integral_const_mul]
  rfl

theorem ouFlow_time : Specs.ouTime := by
  intro n t ht h hh C b d dd x
  have h1 := hh.of_le (show 1 ≤ 2 by norm_num)
  have h2 := hh.fderiv_right (m := 1) (by norm_num)
  have D := ouInt t x h2.continuous d
  have DD := ouInt t x (h2.continuous_fderiv one_ne_zero) dd
  obtain ⟨hc, hD, hDD⟩ := ouFlow_spatial t h hh C b d dd
  have first (i : Fin n) : coordD i (ouFlow t h) x =
      a t * ∫ g, coordD i h (z t x g) ∂stdGaussian (E n) := by
    unfold coordD
    rw [hD, Pi.smul_apply, smul_apply]
    exact congrArg (fun r => a t * r) (ContinuousLinearMap.integral_apply D (e i))
  have second (i : Fin n) : coordD i (coordD i (ouFlow t h)) x =
      a t ^ 2 * ouFlow t (coordD i (coordD i h)) x := by
    rw [coord2 hc, hDD, Pi.smul_apply, smul_apply,
      smul_apply, smul_eq_mul]
    apply congrArg (fun r => a t ^ 2 * r)
    change (∫ g, fderiv ℝ (fderiv ℝ h) (z t x g) ∂stdGaussian (E n)) (e i) (e i) = _
    rw [ContinuousLinearMap.integral_apply DD,
      ContinuousLinearMap.integral_apply (DD.apply_continuousLinearMap (e i))]
    exact integral_congr_ae (.of_forall fun g => (coord2 hh (z t x g) i i).symm)
  let W := fun (i : Fin n) (g : E n) =>
    q t * (g i * coordD i h (z t x g)) - (a t * x i) * coordD i h (z t x g)
  have split (g : E n) : fderiv ℝ h (z t x g) (vel t x g) = ∑ i, W i g := by
    rw [expandD]
    apply Finset.sum_congr rfl
    intro i _
    simp only [W, coordD, e, vel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have ib := ibpData t x hh d dd
  have fi (i : Fin n) : Integrable (fun g => (a t * x i) * coordD i h (z t x g))
      (stdGaussian (E n)) := (D.apply_continuousLinearMap (e i)).const_mul _
  have wi (i : Fin n) : Integrable (W i) (stdGaussian (E n)) :=
    ((ib i).1.const_mul (q t)).sub (fi i)
  have eq : (∫ g, fderiv ℝ h (z t x g) (vel t x g) ∂stdGaussian (E n)) =
      (∑ i, coordD i (coordD i (ouFlow t h)) x) - ∑ i, x i * coordD i (ouFlow t h) x := by
    simp_rw [split]
    rw [integral_finsetSum _ (fun i _ => wi i), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold W
    rw [integral_sub ((ib i).1.const_mul (q t)) (fi i), integral_const_mul,
      integral_const_mul, (ib i).2, first, second, ← mul_assoc (q t)]
    rw [show q t * s t = a t ^ 2 from div_mul_cancel₀ _ (s_pos ht).ne']
    ring
  rw [← eq]
  exact timeDiff ht h1 b d x

end JointAnalysis.AN08
