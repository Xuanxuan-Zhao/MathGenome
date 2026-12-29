import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SobolevRepresentation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SobolevPrimitives
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Quadrature
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Polynomial.BigOperators

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace JointExpansions.AN13.Sobolev
open Quadrature
variable {m n r : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ] {q : Rule m} {a b : ℝ}

private lemma support_ae (h : onInterval μ q a b) : ∀ᵐ x ∂μ, x ∈ Icc a b :=
  mem_of_superset Measure.support_mem_ae h.2.1

private lemma kernel_cont (hr : r ≠ 1) :
    Continuous (Function.uncurry (kernel r)) := by
  change Continuous (fun z : ℝ × ℝ => kernel r z.1 z.2)
  simp only [kernel, ite_eq_right hr]
  fun_prop

private lemma kernel_meas (r : ℕ) : Measurable (Function.uncurry (kernel r)) := by
  by_cases hr : r = 1
  · change Measurable (fun z : ℝ × ℝ => kernel r z.1 z.2)
    simp only [kernel, ite_eq_left hr]
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const
  exact (kernel_cont hr).measurable

private lemma kernel_bound (a b : ℝ) (r : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, ∀ t ∈ Icc a b, ‖kernel r x t‖ ≤ C := by
  by_cases hr : r = 1
  · refine ⟨1, fun x _ t _ => ?_⟩
    simp only [kernel, ite_eq_left hr]
    split <;> simp
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := a) (b := b))).bddAbove_image (kernel_cont hr).norm.continuousOn
  exact ⟨C, fun x hx t ht => hC (mem_image_of_mem _ (mk_mem_prod hx ht))⟩

theorem errorKernel_properties : kernelSpec := by
  intro m μ inst q a b h r hr
  unfold errorKernel Spec.integral Spec.evaluate
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((kernel_meas r).stronglyMeasurable.integral_prod_left
      (μ := μ)).measurable.sub ?_
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_const.mul ((kernel_meas r).comp
      (measurable_const.prodMk measurable_id))
  · obtain ⟨C, hC⟩ := kernel_bound a b r
    refine ⟨C * μ.real univ + ∑ i, ‖q.weight i‖ * C, fun t ht => ?_⟩
    rw [← Real.norm_eq_abs]
    apply (norm_sub_le _ _).trans
    refine add_le_add (norm_integral_le_of_norm_le_const
      ((support_ae h).mono fun x hx => hC x hx t ht)) ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (h.2.2 i) t ht) (norm_nonneg _)
  · intro h2
    have hc := kernel_cont (show r ≠ 1 by omega)
    apply Continuous.sub
    · have hi := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun t x => kernel r x t) (hc.comp continuous_swap)
        (isCompact_Icc (a := a) (b := b))
      rwa [Measure.restrict_eq_self_of_ae_mem (support_ae h)] at hi
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (hc.comp (continuous_const.prodMk continuous_id))
  · intro he t
    have heq (x : ℝ) (hx : x ∈ Icc a b) :
        kernel r x t = (Ioc t b).indicator (fun _ => (1 : ℝ)) x := by
      simp [kernel, he, indicator, hx.2]
    exact congrArg₂ (· - ·) (integral_congr_ae ((support_ae h).mono heq))
      (Finset.sum_congr rfl fun i _ => congrArg (q.weight i * ·) (heq _ (h.2.2 i)))

private lemma product_integrable (h : onInterval μ q a b) (r : ℕ)
    {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Icc a b))) :
    Integrable (Function.uncurry (fun x t => kernel r x t * g t))
      (μ.prod (volume.restrict (Icc a b))) := by
  obtain ⟨C, hC⟩ := kernel_bound a b r
  apply (hg.comp_snd μ).bdd_mul (c := C) (kernel_meas r).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (support_ae h),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
    with z hx ht using hC z.1 hx z.2 ht

private lemma poly_part (a : ℝ) (n : ℕ) (d : ℕ → ℝ) :
    (fun x => ∑ j ∈ Finset.range (n+1), (x-a)^j / (Nat.factorial j : ℝ) * d j)
      ∈ polynomials n := by
  let P (j : ℕ) : Polynomial ℝ := (Polynomial.X - Polynomial.C a)^j *
    Polynomial.C ((Nat.factorial j : ℝ)⁻¹ * d j)
  refine ⟨∑ j ∈ Finset.range (n+1), P j, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    unfold P
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C, add_zero]
    apply Polynomial.natDegree_pow_le.trans
    rw [Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  · funext x
    simp [P, Polynomial.eval_finsetSum, div_eq_mul_inv, mul_assoc]

private lemma remainder_error (h : onInterval μ q a b) (r : ℕ)
    {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Icc a b))) :
    (∫ x, (∫ t in Icc a b, kernel r x t * g t) ∂μ) -
      (∑ i, q.weight i * ∫ t in Icc a b, kernel r (q.node i) t * g t) =
    ∫ t in Icc a b, errorKernel μ q r t * g t := by
  have hi := product_integrable h r hg
  have hswap := integral_integral_swap hi
  have hμ : Integrable (fun t => ∫ x, kernel r x t * g t ∂μ)
      (volume.restrict (Icc a b)) := hi.integral_prod_right
  simp_rw [integral_mul_const] at hswap hμ
  obtain ⟨C, hC⟩ := kernel_bound a b r
  have hq (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun t => q.weight i * (kernel r (q.node i) t * g t))
        (volume.restrict (Icc a b)) := by
    apply Integrable.const_mul
    have hm : Measurable (kernel r (q.node i)) :=
      (kernel_meas r).comp (measurable_const.prodMk measurable_id)
    exact hg.bdd_mul hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hC _ (h.2.2 i) t ht)
  unfold errorKernel Spec.integral Spec.evaluate
  simp_rw [sub_mul, Finset.sum_mul, mul_assoc]
  rw [hswap, integral_sub hμ (integrable_finsetSum _ hq), integral_finsetSum _ hq]
  simp_rw [integral_const_mul]

theorem representation : representationSpec := by
  intro m μ inst q a b h n hex p hp f g hg hf
  let d (j : ℕ) := iteratedDerivWithin j f (Icc a b) a
  let T (x : ℝ) := ∑ j ∈ Finset.range (n+1), (x-a)^j / (Nat.factorial j : ℝ) * d j
  let R (x : ℝ) := ∫ t in Icc a b, kernel (n+1) x t * g t
  have he : EqOn f (fun x => T x + R x) (Icc a b) := expansion h.1 hp hg hf
  have hT : Integrable T μ := by
    have ht : Continuous T := by unfold T; fun_prop
    have hu : Integrable T (μ.restrict (Icc a b)) :=
      ht.continuousOn.integrableOn_compact isCompact_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem (support_ae h)] at hu
  have hR : Integrable R μ := (product_integrable h (n+1) (hg.integrable hp)).integral_prod_left
  have hfμ : (∫ x, f x ∂μ) = (∫ x, T x ∂μ) + ∫ x, R x ∂μ :=
    (integral_congr_ae ((support_ae h).mono fun x hx => he hx)).trans (integral_add hT hR)
  have hfq : evaluate q f = evaluate q T + evaluate q R := by
    unfold evaluate Spec.evaluate
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he (h.2.2 i), mul_add]
  have hc : (∫ x, T x ∂μ) = evaluate q T := hex T (poly_part a n d)
  unfold Spec.integral
  unfold evaluate at hfq hc
  rw [hfμ, hfq, hc, add_sub_add_left_eq_sub]
  exact remainder_error h (n+1) (hg.integrable hp)

end JointExpansions.AN13.Sobolev
