import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DebyeLaplace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C05_BESSEL_K_INTEGRAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_LAPLACE
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Filter Set Metric Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace JointExpansions.AN14.DebyeLaplace
open AN15 AN15.Laplace

theorem whole : Specs.whole := by
  intro ν z hn hz
  have hp : 0 < (↑(ν*z) : ℂ).re := mul_pos hn hz
  rw [(besselK_integrals.1 ν _ hp).2, Cosh.sol_eq _ _ hp, Cosh.L]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  simp only [Cosh.m, pow_zero, one_mul, phase, Complex.real_smul, mul_one,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub]
  congr 1
  ring

lemma dp (z : ℝ) : 0 < d z := by unfold d; positivity

lemma ch {z : ℝ} (hz : 0 < z) : z * Real.cosh (center z) = d z := by
  rw [center, Real.cosh_arsinh, d]
  nth_rw 1 [← Real.sqrt_sq hz.le]
  rw [← Real.sqrt_mul (sq_nonneg z)]
  congr 1
  field_simp
  ring

lemma sh {z : ℝ} (hz : 0 < z) : z * Real.sinh (center z) = 1 := by
  rw [center, Real.sinh_arsinh]
  field_simp

lemma gap {z : ℝ} (hz : 0 < z) (t : ℝ) :
    z / 2 * (t - center z)^2 ≤ phase z t - eta z := by
  let c := center z
  let f := fun x => phase z x - z/2 * (x-c)^2
  let g := fun x => z * Real.sinh x - 1 - z * (x-c)
  have hf (x : ℝ) : HasDerivAt f (g x) x := by
    convert! (((Real.hasDerivAt_cosh x).const_mul z).sub (hasDerivAt_id' x)).sub
      ((((hasDerivAt_id' x).sub_const c).pow 2).const_mul (z/2)) using 1
    simp [g]; ring
  have hg (x : ℝ) : HasDerivAt g (z * Real.cosh x - z) x := by
    simpa [g] using! (((Real.hasDerivAt_sinh x).const_mul z).sub_const 1).sub
      (((hasDerivAt_id' x).sub_const c).const_mul z)
  have cv : ConvexOn ℝ univ f :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => (hg x).hasDerivWithinAt)
      (fun x _ => sub_nonneg.mpr (le_mul_of_one_le_right hz.le (Real.one_le_cosh x)))
  have hm := cv.isMinOn_of_rightDeriv_eq_zero (x := c) (by simp)
    (by rw [(hf c).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi c)]
        simp [g, c, sh hz])
  have h : f c ≤ f t := hm (mem_univ t)
  simp [f, c, phase, ch hz] at h
  unfold phase eta
  linarith

theorem minimum : Specs.minimum := by
  intro z hz
  refine ⟨by simp [phase, eta, ch hz], gap hz, ?_⟩
  let p := coord.toContinuousLinearEquiv.toContinuousLinearMap
  have hp (x : E) : HasFDerivAt (fun y => center z + coord y) p x :=
    (p.hasFDerivAt).const_add _
  have df : fderiv ℝ (shifted z) =
      fun x => z • (Real.sinh (center z + coord x) • p) - p := by
    funext x
    exact (((hp x).cosh.const_smul z).sub (hp x)).fderiv
  constructor
  · rw [df]
    simp [smul_smul, sh hz]
  intro x y
  rw [hess, df]
  erw [((((hp 0).sinh.smul_const p).const_smul z).sub_const p).fderiv]
  rw [← coord.inner_map_map x y, Real.inner_apply]
  simp [p]
  rw [← ch hz]
  ring

lemma smooth (z : ℝ) : ContDiff ℝ ∞ (shifted z) := by
  unfold shifted phase
  fun_prop

lemma invBound {z : ℝ} (hz : 0 < z) : ‖(hess (shifted z) 0).inverse‖ ≤ 1 := by
  let A := hess (shifted z) 0
  change ‖A.inverse‖ ≤ 1
  by_cases h : A.IsInvertible
  · obtain ⟨e, he⟩ := h
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    let x := A.inverse y
    have hxy : A x = y := by
      unfold x
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    have hd : 1 ≤ d z := by
      unfold d
      exact Real.one_le_sqrt.mpr (by nlinarith)
    have hl : ‖x‖^2 ≤ ‖y‖ * ‖x‖ := calc
      _ ≤ d z * ‖x‖^2 := le_mul_of_one_le_left (sq_nonneg _) hd
      _ = A x x := by rw [show A x x = _ from (minimum z hz).2.2.2 x x,
        real_inner_self_eq_norm_sq]
      _ ≤ _ := by rw [hxy]; exact le_trans (le_abs_self _) (y.le_opNorm x)
    change ‖x‖ ≤ 1 * ‖y‖
    nlinarith [norm_nonneg y]
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible h]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    change ‖(0 : E)‖ ≤ _
    simp

variable {a b : ℝ}

lemma jets (ha : 0 < a) (n : ℕ) : ∃ C : ℝ, ∀ i : Icc a b, ∀ x ∈ ball (0 : E) 1,
    ‖iteratedFDeriv ℝ n (shifted i) x‖ ≤ C := by
  let f := fun x : E => Real.cosh (coord x)
  let g := fun x : E => coord x
  let c := fun i : Icc a b => coord.symm (center i)
  have hc : Continuous c := by
    have hi (i : Icc a b) : i.val ≠ 0 := (ha.trans_le i.property.1).ne'
    exact coord.symm.continuous.comp (Real.continuous_arsinh.comp
      (continuous_const.div continuous_subtype_val hi))
  have hf : ContDiff ℝ n f := by unfold f; fun_prop
  have hg : ContDiff ℝ n g := by unfold g; fun_prop
  have he (i : Icc a b) (x : E) : iteratedFDeriv ℝ n (shifted i) x =
      i.val • iteratedFDeriv ℝ n f (c i + x) - iteratedFDeriv ℝ n g (c i + x) := by
    have eq : shifted i = fun y => (i.val • f - g) (c i + y) := by
      ext y
      simp [shifted, phase, c, f, g]
    rw [eq, iteratedFDeriv_comp_add_left, iteratedFDeriv_sub_apply (f := i.val • f)
      (hf.contDiffAt.const_smul i.val) hg.contDiffAt, iteratedFDeriv_const_smul_apply hf.contDiffAt]
  have h := (isCompact_univ (X := Icc a b)).prod (isCompact_closedBall (0 : E) 1)
  have hcx := (hc.comp (continuous_fst (Y := E))).add continuous_snd
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn
    (((continuous_subtype_val.comp continuous_fst).smul
      ((hf.continuous_iteratedFDeriv le_rfl).comp hcx)).sub
      ((hg.continuous_iteratedFDeriv le_rfl).comp hcx)).continuousOn
  exact ⟨C, fun i x hx => by rw [he]; exact hC (i,x) ⟨mem_univ _, ball_subset_closedBall hx⟩⟩

def H (z : ℝ) : Op E := d z • ContinuousLinearMap.id ℝ E

lemma detH (z : ℝ) : (H z).det = d z := by
  change LinearMap.det (d z • (LinearMap.id : E →ₗ[ℝ] E)) = _
  simp [LinearMap.det_smul, E, Laplace.Space]

lemma zero (z : ℝ) (hz : 0 < z) : shifted z 0 = eta z := by
  simpa [shifted] using (minimum z hz).1

lemma bound (ha : 0 < a) (i : Icc a b) (x : E) :
    a/2 * ‖x‖^2 ≤ shifted i x - shifted i 0 := by
  have hi := ha.trans_le i.property.1
  rw [zero _ hi]
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right i.property.1 (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
  have he : (coord x)^2 = ‖x‖^2 := by
    rw [← coord.norm_map x, Real.norm_eq_abs, sq_abs]
  simpa only [shifted, add_sub_cancel_left, he] using gap hi (center i + coord x)

lemma mass (ha : 0 < a) : ∃ M : ℝ, ∀ i : Icc a b,
    let w := fun x => Real.exp (-1 * (shifted i x - shifted i 0)) * ‖(1:ℂ)‖
    IntegrableOn w univ ∧ (∫ x in univ, w x) ≤ M := by
  let G := fun x : E => Real.exp (-(a/2) * (coord x)^2)
  have hG : Integrable G := (coord.measurePreserving.integrable_comp_emb
    coord.toHomeomorph.measurableEmbedding).mpr (integrable_exp_neg_mul_sq (half_pos ha))
  refine ⟨∫ x, G x, fun i => ?_⟩
  simp only [integrableOn_univ, setIntegral_univ, norm_one, mul_one, neg_one_mul]
  let w := fun x => Real.exp (-(shifted i x - shifted i 0))
  have hw : w ≤ G := by
    intro x
    have he : (coord x)^2 = ‖x‖^2 := by
      rw [← coord.norm_map x, Real.norm_eq_abs, sq_abs]
    apply Real.exp_le_exp.mpr
    rw [he, neg_mul]
    exact neg_le_neg (bound ha i x)
  have hw' : Integrable w := hG.mono' (by
    have := (smooth i).continuous
    exact (Real.continuous_exp.comp (this.sub (continuous_const (y := shifted i 0))).neg).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hw x)
  exact ⟨hw', integral_mono hw' hG hw⟩

lemma integral (ν z : ℝ) (hn : 0 < ν) (hz : 0 < z) :
    besselK ν (↑(ν*z) : ℂ) =
    (∫ x : E, Real.exp (-ν * shifted z x) • (1 : ℂ)) / 2 := by
  rw [whole ν z hn hz, ← integral_add_left_eq_self
    (fun t => Real.exp (-ν * phase z t) • (1 : ℂ)) (center z)]
  exact congrArg (· / 2) (coord.measurePreserving.integral_comp
    coord.toHomeomorph.measurableEmbedding
    (fun t => Real.exp (-ν * phase z (center z + t)) • (1 : ℂ))).symm

lemma root (z : ℝ) (L : Op E) (hp : ∀ x, 0 ≤ ⟪L x,x⟫) (hs : L * L = H z) :
    L = Real.sqrt (d z) • ContinuousLinearMap.id ℝ E := by
  let v := coord.symm 1
  have hv : coord v = 1 := coord.apply_symm_apply _
  have h (x : E) : x = coord x • v := coord.injective (by simp [hv])
  have hl : 0 ≤ coord (L v) := by
    simpa [Real.inner_apply, hv] using
      (show 0 ≤ ⟪coord (L v),coord v⟫ by rw [coord.inner_map_map]; exact hp v)
  have he : L (L v) = d z • v := DFunLike.congr_fun hs v
  have he' : coord (L v)^2 = d z := by
    have e := congrArg coord he
    nth_rw 1 [h (L v)] at e
    simpa [map_smul, hv, sq] using e
  have hr : Real.sqrt (d z) = coord (L v) := by rw [← he', Real.sqrt_sq hl]
  apply ContinuousLinearMap.ext
  intro x
  apply coord.injective
  rw [hr, smul_apply, ContinuousLinearMap.id_apply]
  nth_rw 1 [h x]
  simp [mul_comm]

lemma normalize {ν : ℝ} (z : ℝ) (s e : ℂ) :
    (Real.exp (-ν * eta z) •
      (((2 * Real.pi / ν) ^ ((↑(1:ℕ) : ℝ) / 2)) • (s + e))) / 2 =
    lead ν z • ((Real.sqrt (d z) : ℂ) * s + Real.sqrt (d z) • e) := by
  have he : (2 * Real.pi / ν) ^ ((↑(1:ℕ) : ℝ) / 2) =
      2 * Real.sqrt (Real.pi / (2 * ν)) := by
    rw [Nat.cast_one, ← Real.sqrt_eq_rpow,
      show 2 * Real.pi / ν = 2^2 * (Real.pi / (2 * ν)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h : (Real.sqrt (d z) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (dp z)).ne'
  rw [he]
  simp only [lead, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv]
  field_simp

set_option maxHeartbeats 1200000 in
theorem uniform : Specs.uniform := by
  intro a b ha
  let I := Icc a b
  have hi (i : I) : 0 < i.val := ha.trans_le i.property.1
  obtain ⟨M,hM⟩ := mass (b := b) ha
  have h := AN15.Laplace.expansion (d := 1) I (fun _ => univ)
    (fun i => shifted i) (fun _ _ => 1) (fun _ => 0) (fun i => H i)
    1 1 M zero_lt_one zero_lt_one
  simp only [zero_add] at h
  obtain ⟨R,hR,δ,hδ,Y,X,L,χ,B,_,_,_,_,hc,hex⟩ := h (by
    intro i
    refine ⟨MeasurableSet.univ.nullMeasurableSet, (smooth i).continuous.aemeasurable,
      aemeasurable_const, fun _ _ => mem_univ _, (smooth i).contDiffOn,
      contDiffOn_const, (minimum _ (hi i)).2.2.1, ?_, ?_, hM i⟩
    · intro x y
      rw [(minimum _ (hi i)).2.2.2]
      simp [H, real_inner_smul_left]
    · intro x hx
      simp only [H, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
      exact mul_pos (dp _) (real_inner_self_pos.mpr hx)) (by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hr : 0 < ρ := hρ
    refine ⟨a/2 * ρ^2, by positivity, fun i x _ _ hx => ?_⟩
    rw [sub_zero] at hx
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hx 2)
      (half_pos ha).le).trans (bound ha i x)) (by
    refine Or.inr ⟨fun n _ => jets ha n, ?_, 1, fun i => invBound (hi i)⟩
    intro n
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
      ((show ContDiff ℝ n (fun _ : E => (1 : ℂ)) from contDiff_const).continuous_iteratedFDeriv
        (m := n) le_rfl).continuousOn
    exact ⟨C, fun _ x hx => hC x (ball_subset_closedBall hx)⟩)
  refine ⟨R,hR,X,?_,?_⟩
  · intro i
    obtain ⟨_,pos,sq,y0,dy,hy,x0,hx,_⟩ := hc i
    refine ⟨x0, fun u hu => (hx u hu).1.contDiffWithinAt, fun u hu => ?_,
      ⟨L i ∘ Y i, by simp [y0], ?_, fun u hu => (hx u hu).2.2.1⟩, ?_⟩
    · rw [(hx u hu).2.2.2, zero _ (hi i)]
    · have hy0 := ((hy 0 (mem_ball_self hδ)).1.differentiableAt
        (by simp)).hasFDerivAt
      rw [((L i).hasFDerivAt.comp 0 hy0).fderiv, dy, ContinuousLinearMap.comp_id]
      exact root _ _ pos sq
    · obtain ⟨_,_,e⟩ := (hex 1 le_rfl)
      obtain ⟨ν,hν⟩ := e.exists
      obtain ⟨_,_,hb⟩ := hν i
      simpa [jac, detH] using (hb (fun _ => 1) EventuallyEq.rfl).1
  · intro N hN
    obtain ⟨C,hC,hν⟩ := hex N hN
    have hd := Real.sqrt_pos.mpr (dp b)
    refine ⟨Real.sqrt (d b) * C, mul_pos hd hC, ?_⟩
    filter_upwards [hν,eventually_gt_atTop (0:ℝ)] with ν h hn
    intro i
    obtain ⟨e,he,hb⟩ := h i
    refine ⟨Real.sqrt (d i) • e, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
      have hm : Real.sqrt (d i) ≤ Real.sqrt (d b) := Real.sqrt_le_sqrt
        (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (hi i).le i.property.2 2) _))
      exact mul_le_mul hm he (norm_nonneg _) hd.le
    · have heq := (hb (fun _ => 1) EventuallyEq.rfl).2
      simp only [setIntegral_univ, one_smul, zero _ (hi i)] at heq
      rw [integral ν i hn (hi i), heq]
      exact normalize i _ e

end JointExpansions.AN14.DebyeLaplace
