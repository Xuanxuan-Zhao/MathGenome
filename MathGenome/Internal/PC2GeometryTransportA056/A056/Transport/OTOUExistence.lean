import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUExistence
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFPTests
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace A056.OT.OUExistence
open private genReg from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFPTests
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {κ t : ℝ} {φ : E n → ℝ}

private lemma pot (κ : ℝ) : ContDiff ℝ 1 (ouPotential (n := n) κ) := by
  unfold ouPotential
  simp_rw [div_eq_mul_inv]
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).mul contDiff_const

private lemma grad (κ : ℝ) (x : E n) : gradient (ouPotential κ) x = κ • x := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, real_inner_smul_left]
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul κ).mul_const (2:ℝ)⁻¹)
  unfold ouPotential
  simp_rw [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  <;> ring

private lemma vc (κ : ℝ) : Continuous (ouVariance κ) := by
  unfold ouVariance
  split_ifs <;> fun_prop

private lemma vp (hk : 0 ≤ κ) (ht : 0 < t) : 0 < ouVariance κ t := by
  unfold ouVariance
  split_ifs with h
  · positivity
  have k := hk.lt_of_ne (Ne.symm h)
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos k ht]))) k

private lemma vd (κ t : ℝ) :
    HasDerivAt (ouVariance κ) (2 * (1 - κ * ouVariance κ t)) t := by
  unfold ouVariance
  split_ifs with h
  · subst κ
    simpa using (hasDerivAt_id' t).const_mul 2
  · convert (((hasDerivAt_id' t).const_mul (-2 * κ)).exp.const_sub 1).div_const κ using 1
    field_simp
    ring

private lemma path (hk : 0 ≤ κ) (ht : 0 < t) (x g : E n) :
    HasDerivAt (fun s => ouMap κ s (x,g))
      ((-κ) • ouMap κ t (x,g) + (Real.sqrt (ouVariance κ t))⁻¹ • g) t := by
  have p := vp hk ht
  have b := Real.sqrt_pos.mpr p
  unfold ouMap
  convert ((((hasDerivAt_id' t).const_mul (-κ)).exp.smul_const x).add
    (((vd κ t).sqrt p.ne').smul_const g)) using 1
  simp only [smul_add, smul_smul, add_assoc, ← add_smul]
  congr 2
  · ring
  · field_simp
    rw [Real.sq_sqrt p.le]
    ring

private lemma gsq : Integrable (fun g : E n => ‖g‖ ^ 2) (stdGaussian (E n)) := by
  simpa using GaussianKernel.secondMoment (0 : E n) 1

private lemma ibp (hf : ContDiff ℝ ∞ φ) (cf : HasCompactSupport φ)
    (m : E n) {b : ℝ} (hb : b ≠ 0) :
    (∫ g, fderiv ℝ φ (m + b • g) g ∂stdGaussian (E n)) =
      b * ∫ g, Laplacian.laplacian φ (m + b • g) ∂stdGaussian (E n) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let T : E n ≃ₜ E n := (Homeomorph.smulOfNeZero b hb).trans (Homeomorph.addLeft m)
  let D := fderiv ℝ φ
  let H := fderiv ℝ D
  have cd : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  have cH : Continuous H := cd.continuous_fderiv (by simp)
  have sd : HasCompactSupport (D ∘ T) := (cf.fderiv ℝ).comp_homeomorph T
  have sh : HasCompactSupport (H ∘ T) := ((cf.fderiv ℝ).fderiv ℝ).comp_homeomorph T
  have ct : ContDiff ℝ ∞ T := by
    change ContDiff ℝ ∞ (fun g : E n => m + b • g)
    fun_prop
  let P := fun i (g : E n) => D (T g) (e i)
  have sp (i) : HasCompactSupport (P i) := by
    apply HasCompactSupport.of_support_subset_isCompact sd.isCompact
    intro g hg
    apply subset_tsupport
    intro h
    exact hg (by change D (T g) = 0 at h; simp [P,h])
  have cp (i) : ContDiff ℝ 1 (P i) :=
    ((cd.comp ct).clm_apply contDiff_const).of_le (by simp)
  have eq (i) : (∫ g, g i * P i g ∂stdGaussian (E n)) =
      b * ∫ g, H (T g) (e i) (e i) ∂stdGaussian (E n) := by
    rw [GaussianKernel.byParts i _ (cp i) (sp i), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    have dt : HasFDerivAt T (b • ContinuousLinearMap.id ℝ (E n)) g :=
      ((hasFDerivAt_id g).const_smul b).const_add m
    have h := (((cd.differentiable (by simp) (T g)).hasFDerivAt.comp g dt).clm_apply
      (hasFDerivAt_const (e i) g (𝕜 := ℝ)))
    change fderiv ℝ (fun y => (D ∘ T) y (e i)) g _ = _
    rw [h.fderiv]
    simp [H,e]
  have l (g : E n) : D (T g) g = ∑ i, g i * P i g := by
    simpa [e,P] using (congrArg (D (T g)) (e.sum_repr g)).symm
  have r (g : E n) : Laplacian.laplacian φ (T g) = ∑ i, H (T g) (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ e]
    simp [H,D,iteratedFDeriv_two_apply]
  change (∫ g, D (T g) g ∂stdGaussian (E n)) = b * ∫ g, Laplacian.laplacian φ (T g) ∂stdGaussian (E n)
  simp_rw [l,r]
  rw [integral_finsetSum,integral_finsetSum,Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => eq i
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.of_support_subset_isCompact sh.isCompact
    intro g hg
    apply subset_tsupport
    intro h
    exact hg (by change H (T g) = 0 at h; simp [h])
  · intro i _
    exact (Continuous.mul (by fun_prop) (cp i).continuous).integrable_of_hasCompactSupport (sp i).mul_left

private lemma driftReg (κ : ℝ) (hf : ContDiff ℝ ∞ φ) (cf : HasCompactSupport φ) :
    Continuous (fun y => fderiv ℝ φ y (κ • y)) ∧
    HasCompactSupport (fun y => fderiv ℝ φ y (κ • y)) := by
  refine ⟨(hf.continuous_fderiv (by simp)).clm_apply (by fun_prop), ?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (cf.fderiv ℝ).isCompact
  intro y hy
  apply subset_tsupport
  intro h
  exact hy (by simp [h])

theorem derivative : OUExistenceSpec.derivative := by
  intro n κ hk φ hf cf x t ht
  let b := fun s => Real.sqrt (ouVariance κ s)
  have hb : b t ≠ 0 := (Real.sqrt_pos.mpr (vp hk ht)).ne'
  let Y := fun s (g : E n) => ouMap κ s (x,g)
  have cy (s) : Continuous (Y s) := by unfold Y ouMap; fun_prop
  let R := fun y => fderiv ℝ φ y (κ • y)
  let A := fun s (g : E n) => fderiv ℝ φ (Y s g) g
  let J := fun s g => (b s)⁻¹ * A s g - R (Y s g)
  have cd := hf.continuous_fderiv (by simp)
  have ca (s) : Continuous (A s) := (cd.comp (cy s)).clm_apply continuous_id
  obtain ⟨cr,sr⟩ := driftReg κ hf cf
  obtain ⟨C,hC⟩ := (cf.fderiv ℝ).exists_bound_of_continuous cd
  obtain ⟨K,hK⟩ := sr.exists_bound_of_continuous cr
  have est (s) (g : E n) : ‖A s g‖ ≤ C * ‖g‖ :=
    ((fderiv ℝ φ (Y s g)).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have ig : Integrable (fun g : E n => ‖g‖) (stdGaussian (E n)) :=
    IsGaussian.integrable_id.norm
  have ia : Integrable (A t) (stdGaussian (E n)) :=
    (ig.const_mul C).mono' (ca t).aestronglyMeasurable (ae_of_all _ (est t))
  have ir : Integrable (fun g => R (Y t g)) (stdGaussian (E n)) :=
    Integrable.of_bound (cr.comp (cy t)).aestronglyMeasurable K (ae_of_all _ fun _ => hK _)
  let M := ‖(b t)⁻¹‖ + 1
  have cb : Continuous b := (vc κ).sqrt
  have nb : {s | 0 < s ∧ ‖(b s)⁻¹‖ < M} ∈ 𝓝 t :=
    inter_mem (Ioi_mem_nhds ht) (((cb.continuousAt.inv₀ hb).norm).eventually
      (gt_mem_nhds (show ‖(b t)⁻¹‖ < M by unfold M; linarith)))
  obtain ⟨B,hB⟩ := cf.exists_bound_of_continuous hf.continuous
  have der := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian (E n)) (F := fun s g => φ (Y s g)) (F' := J)
    nb (Eventually.of_forall fun s => (hf.continuous.comp (cy s)).aestronglyMeasurable)
    (Integrable.of_bound (hf.continuous.comp (cy t)).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _))
    (((ca t).const_mul _).sub (cr.comp (cy t))).aestronglyMeasurable
    (ae_of_all _ fun g s hs => (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hs.2.le (est s g) (norm_nonneg _) (by unfold M; positivity)))
      (hK _)))
    (((ig.const_mul C).const_mul M).add (integrable_const K))
    (ae_of_all _ fun g s hs => by
      have d := (hf.differentiable (by simp) (Y s g)).hasFDerivAt.comp_hasDerivAt s
        (path hk hs.1 x g)
      simpa [Function.comp_def,Y,J,A,R,b,map_add,sub_eq_add_neg,add_comm] using d)).2
  have eq : (∫ g, J t g ∂stdGaussian (E n)) =
      ∫ g, fpGenerator (ouPotential κ) φ (Y t g) ∂stdGaussian (E n) := by
    have e : (∫ g, A t g ∂stdGaussian (E n)) =
        b t * ∫ g, Laplacian.laplacian φ (Y t g) ∂stdGaussian (E n) :=
      ibp hf cf (Real.exp (-κ * t) • x) hb
    have gg := genReg (pot κ) hf cf
    obtain ⟨L,hL⟩ := gg.2.exists_bound_of_continuous gg.1
    have ij : Integrable (fun g => fpGenerator (ouPotential κ) φ (Y t g)) (stdGaussian (E n)) :=
      Integrable.of_bound (gg.1.comp (cy t)).aestronglyMeasurable L (ae_of_all _ fun _ => hL _)
    have ex (g) : Laplacian.laplacian φ (Y t g) =
        fpGenerator (ouPotential κ) φ (Y t g) + R (Y t g) := by
      rw [fpGenerator,grad,real_inner_comm,inner_gradient_left,sub_add_cancel]
    unfold J
    rw [integral_sub (ia.const_mul _) ir,integral_const_mul,e,inv_mul_cancel_left₀ hb]
    simp_rw [ex]
    rw [integral_add ij ir,add_sub_cancel_right]
  rw [eq] at der
  exact der

private lemma cm (κ : ℝ) :
    Continuous (fun z : ℝ × (E n × E n) => ouMap κ z.1 z.2) := by
  have hv := vc κ
  unfold ouMap
  fun_prop

private lemma cy (κ t : ℝ) : Continuous (ouMap (n := n) κ t) :=
  (cm κ).comp (continuous_const.prodMk continuous_id)

private lemma mapInt (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (h : Continuous φ) :
    (∫ y, φ y ∂(ouFlow κ t μ : Measure (E n))) =
      ∫ z, φ (ouMap κ t z) ∂(μ : Measure (E n)).prod (stdGaussian (E n)) :=
  integral_map (cy κ t).measurable.aemeasurable h.aestronglyMeasurable

private lemma narrow (κ : ℝ) (μ : ProbabilityMeasure (E n)) :
    Continuous (fun t => ouFlow κ t μ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simp_rw [mapInt μ κ _ f.continuous]
  exact continuous_of_dominated (fun t => (f.continuous.comp (cy κ t)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun z => f.norm_coe_le_norm _) (integrable_const ‖f‖)
    (ae_of_all _ fun z => f.continuous.comp ((cm κ).comp (continuous_id.prodMk continuous_const)))

private def kernel (κ : ℝ) (φ : E n → ℝ) (s : ℝ) (x : E n) :=
  ∫ g, φ (ouMap κ s (x,g)) ∂stdGaussian (E n)

private lemma kc (κ : ℝ) (h : Continuous φ) (c : HasCompactSupport φ) :
    Continuous (fun p : ℝ × E n => kernel κ φ p.1 p.2) := by
  obtain ⟨B,hB⟩ := c.exists_bound_of_continuous h
  unfold kernel
  exact continuous_of_dominated
    (fun p => (h.comp ((cy κ p.1).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun g => hB _) (integrable_const B)
    (ae_of_all _ fun g => h.comp ((cm κ).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))

private lemma expInt (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (h : Continuous φ)
    (c : HasCompactSupport φ) :
    (∫ y, φ y ∂(ouFlow κ t μ : Measure (E n))) =
      ∫ x, kernel κ φ t x ∂(μ : Measure (E n)) := by
  obtain ⟨B,hB⟩ := c.exists_bound_of_continuous h
  rw [mapInt μ κ t h]
  exact integral_prod _ (Integrable.of_bound (h.comp (cy κ t)).aestronglyMeasurable B
    (ae_of_all _ fun _ => hB _))

private lemma integrated (hk : 0 ≤ κ) (μ : ProbabilityMeasure (E n))
    (hf : ContDiff ℝ ∞ φ) (cf : HasCompactSupport φ) (ht : 0 ≤ t) :
    (∫ y, φ y ∂(ouFlow κ t μ : Measure (E n))) -
      (∫ y, φ y ∂(ouFlow κ 0 μ : Measure (E n))) =
      ∫ s in (0:ℝ)..t, ∫ y, fpGenerator (ouPotential κ) φ y ∂(ouFlow κ s μ : Measure (E n)) := by
  let L := fpGenerator (ouPotential κ) φ
  obtain ⟨hl,cl⟩ := genReg (pot κ) hf cf
  obtain ⟨B,hB⟩ := cl.exists_bound_of_continuous hl
  have kl := kc κ hl cl
  have kf := kc κ hf.continuous cf
  have eq (x : E n) : (∫ s in (0:ℝ)..t, kernel κ L s x) =
      kernel κ φ t x - kernel κ φ 0 x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (kf.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s hs => derivative hk φ hf cf x s hs.1)
      ((kl.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have ii (s : ℝ) : Integrable (kernel κ φ s) (μ : Measure (E n)) := by
    obtain ⟨A,hA⟩ := cf.exists_bound_of_continuous hf.continuous
    apply Integrable.of_bound (kf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable A
    filter_upwards with x
    unfold kernel
    simpa using norm_integral_le_of_norm_le_const (μ := stdGaussian (E n))
      (f := fun g => φ (ouMap κ s (x,g))) (ae_of_all _ fun _ => hA _)
  simp_rw [expInt μ κ _ hf.continuous cf, expInt μ κ _ hl cl]
  rw [← integral_sub (ii t) (ii 0)]
  simp_rw [← eq,intervalIntegral.integral_of_le ht]
  apply integral_integral_swap
  apply Integrable.of_bound (kl.comp continuous_swap).aestronglyMeasurable B
  filter_upwards with z
  change ‖kernel κ L z.2 z.1‖ ≤ B
  unfold kernel
  simpa using norm_integral_le_of_norm_le_const (μ := stdGaussian (E n))
    (f := fun g => L (ouMap κ z.2 (z.1,g))) (ae_of_all _ fun _ => hB _)

private lemma momentIff (μ : ProbabilityMeasure (E n)) :
    HasFiniteMoment 2 μ ↔ Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E n)) := by
  simpa using euclideanMomentIff (p := 2) (by norm_num) μ

private lemma initial (κ : ℝ) (μ : ProbabilityMeasure (E n)) : ouFlow κ 0 μ = μ := by
  have e : ouMap (n := n) κ 0 = Prod.fst := by
    funext z
    simp [ouMap,ouVariance]
  apply Subtype.ext
  change Measure.map (ouMap κ 0) ((μ : Measure (E n)).prod (stdGaussian (E n))) = _
  rw [e,Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem existence : OUExistenceSpec.existence := by
  intro n κ hk μ hm
  constructor
  · have sol := (OTFPTests.equivalence (pot (n := n) κ) (narrow κ μ).continuousOn).mpr
      (fun _ hf cf _ ht => integrated hk μ hf cf ht)
    rwa [initial] at sol
  intro T hT
  let a := fun s => Real.exp (-κ * s)
  let b := fun s => Real.sqrt (ouVariance κ s)
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := (vc κ).sqrt
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image
    (ca.norm.add cb.norm).continuousOn
  let G := stdGaussian (E n)
  let ν := (μ : Measure (E n)).prod G
  let U := fun z : E n × E n => 2 * B ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  have iu : Integrable U ν :=
    ((((momentIff μ).mp hm).comp_fst G).add
      (gsq.comp_snd (μ : Measure (E n)))).const_mul _
  refine ⟨∫ z, U z ∂ν, fun t ht => ?_⟩
  have e : ‖a t‖ + ‖b t‖ ≤ B := hB (mem_image_of_mem _ ht)
  have e1 := (le_add_of_nonneg_right (norm_nonneg (b t))).trans e
  have e2 := (le_add_of_nonneg_left (norm_nonneg (a t))).trans e
  have bound (z : E n × E n) : ‖ouMap κ t z‖ ^ 2 ≤ U z := by
    have h : ‖ouMap κ t z‖ ≤ B * ‖z.1‖ + B * ‖z.2‖ := by
      refine (norm_add_le (a t • z.1) (b t • z.2)).trans ?_
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    unfold U
    nlinarith [sq_nonneg (B * ‖z.1‖ - B * ‖z.2‖)]
  have i : Integrable (fun z => ‖ouMap κ t z‖ ^ 2) ν := by
    apply iu.mono' ((cy κ t).norm.pow 2).aestronglyMeasurable
    filter_upwards with z
    simpa [Real.norm_eq_abs] using bound z
  constructor
  · apply (momentIff _).mpr
    change Integrable (fun x => ‖x‖ ^ 2) (ν.map (ouMap κ t))
    exact (integrable_map_measure (by fun_prop) (cy κ t).aemeasurable).mpr i
  · rw [mapInt μ κ t (φ := fun x => ‖x‖ ^ 2) (by fun_prop)]
    exact integral_mono i iu bound

end A056.OT.OUExistence
