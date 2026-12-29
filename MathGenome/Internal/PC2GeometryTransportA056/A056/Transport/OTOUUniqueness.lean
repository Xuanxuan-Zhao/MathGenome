import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFourierPDE

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace A056.OT.OUUniqueness
variable {n : ℕ}

private lemma varianceD (κ t s : ℝ) :
    HasDerivAt (fun r => ouVariance κ (t-r)) (-2 * Real.exp (-κ * (t-s)) ^ 2) s := by
  by_cases h : κ = 0
  · subst κ
    simpa [ouVariance] using (((hasDerivAt_id' s).const_sub t).const_mul 2)
  simp only [ouVariance, ite_eq_right h]
  have d := (((((hasDerivAt_id' s).const_sub t).const_mul (-2 * κ)).exp).const_sub 1).div_const κ
  convert d using 1
  rw [sq, ← Real.exp_add, show -κ * (t-s) + -κ * (t-s) = -2 * κ * (t-s) by ring]
  field_simp

private lemma along (h : ℝ → E n → ℂ) (κ s : ℝ) (x : ℝ → E n)
    (dx : HasDerivAt x (κ • x s) s)
    (D : DifferentiableAt ℝ (Function.uncurry h) (s,x s))
    (dt : HasDerivAt (fun r => h r (x s))
      (-(‖x s‖ : ℂ)^2 * h s (x s) - κ * fderiv ℝ (h s) (x s) (x s)) s) :
    HasDerivAt (fun r => h r (x r)) (-(‖x s‖ : ℂ)^2 * h s (x s)) s := by
  let L := fderiv ℝ (Function.uncurry h) (s,x s)
  have a : HasDerivAt (fun r => h r (x s)) (L (1,0)) s :=
    D.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry h) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (x s)))
  have b : HasFDerivAt (h s) (L.comp ((0 : E n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (E n)))) (x s) :=
    D.hasFDerivAt.comp (x s) ((hasFDerivAt_const (𝕜 := ℝ) s (x s)).prodMk (hasFDerivAt_id _))
  have c : HasDerivAt (fun r => h r (x r)) (L (1,κ • x s)) s :=
    D.hasFDerivAt.comp_hasDerivAt (l := Function.uncurry h) s ((hasDerivAt_id' s).prodMk dx)
  refine c.congr_deriv ?_
  rw [show ((1,κ • x s) : ℝ × E n) = (1,0) + κ • ((0,x s) : ℝ × E n) by simp,
      map_add, map_smul, a.unique dt, b.fderiv, Complex.real_smul]
  simp [ContinuousLinearMap.comp_apply]

private lemma flowChar {κ t : ℝ} (hk : 0 ≤ κ) (ht : 0 ≤ t)
    (μ : ProbabilityMeasure (E n)) (ξ : E n) :
    charFun (ouFlow κ t μ : Measure (E n)) ξ =
      charFun (μ : Measure (E n)) (Real.exp (-κ * t) • ξ) *
        Complex.exp (-(ouVariance κ t : ℂ) * (‖ξ‖ : ℂ)^2 / 2) := by
  have hq : 0 ≤ ouVariance κ t := by
    unfold ouVariance
    split
    · positivity
    · exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by have := mul_nonneg hk ht; linarith))) hk
  have g : Complex.exp (-(ouVariance κ t : ℂ) * (‖ξ‖ : ℂ)^2 / 2) =
      charFun (stdGaussian (E n)) (Real.sqrt (ouVariance κ t) • ξ) := by
    rw [charFun_stdGaussian, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow (Real.sqrt _) 2, Real.sq_sqrt hq]
    ring_nf
  rw [g]
  change charFun (((μ : Measure (E n)).prod (stdGaussian (E n))).map (ouMap κ t)) ξ = _
  rw [charFun_apply,
    integral_map (OUData.measurable_map κ t).aemeasurable (by fun_prop),
    charFun_apply, charFun_apply, ← integral_prod_mul]
  simp only [ouMap, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma formula (h : ℝ → E n → ℂ) (κ t : ℝ) (ht : 0 ≤ t) (ξ : E n)
    (C : ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ univ))
    (D : ContDiffOn ℝ 1 (Function.uncurry h) (Ioi 0 ×ˢ univ))
    (P : ∀ s : ℝ, 0 < s → ∀ y : E n, HasDerivAt (fun r => h r y)
      (-(‖y‖ : ℂ)^2 * h s y - κ * fderiv ℝ (h s) y y) s) :
    h t ξ = h 0 (Real.exp (-κ * t) • ξ) *
      Complex.exp (-(ouVariance κ t : ℂ) * (‖ξ‖ : ℂ)^2 / 2) := by
  let x := fun s => Real.exp (-κ * (t-s)) • ξ
  let w := fun s => Complex.exp (-(ouVariance κ (t-s) : ℂ) * (‖ξ‖ : ℂ)^2 / 2)
  let F := fun s => h s (x s) * w s
  have dw (s : ℝ) : HasDerivAt w (w s * (‖x s‖ : ℂ)^2) s := by
    refine (((((varianceD κ t s).ofReal_comp.neg).mul_const ((‖ξ‖ : ℂ)^2)).div_const 2).cexp).congr_deriv ?_
    unfold w x
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    simp only [Pi.neg_apply]
    push_cast
    ring
  have c : ContinuousOn F (Ici 0) := by
    exact (C.comp (f := fun s => (s,x s)) (by unfold x; fun_prop)
      (fun s hs => ⟨hs,mem_univ _⟩)).mul (continuous_iff_continuousAt.mpr
        (fun s => (dw s).continuousAt)).continuousOn
  have d (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt F 0 s := by
    have dx : HasDerivAt x (κ • x s) s := by
      refine ((((hasDerivAt_id' s).const_sub t).const_mul (-κ)).exp.smul_const ξ).congr_deriv ?_
      simp [x, smul_smul, mul_comm]
    have m : (s,x s) ∈ Ioi (0:ℝ) ×ˢ (univ : Set (E n)) := ⟨hs,mem_univ _⟩
    have a := along h κ s x dx
      ((D.differentiableOn (by simp)).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds m))
      (P s hs (x s))
    exact (a.mul (dw s)).congr_deriv (by ring)
  obtain ⟨v,hv⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (show DifferentiableOn ℝ F (Ioi 0) from fun s hs => (d s hs).differentiableAt.differentiableWithinAt)
    (fun {s} hs => (d s hs).deriv)
  have e : EqOn F (fun _ => v) (Ioi 0) := fun {s} hs => hv s hs
  have a := e.of_subset_closure c continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  have b : F t = F 0 := (a ht).trans (a (mem_Ici.mpr (le_refl (0:ℝ)))).symm
  have z : ouVariance κ 0 = 0 := by simp [ouVariance]
  simpa only [F, w, x, sub_self, mul_zero, Real.exp_zero, one_smul, z, Complex.ofReal_zero,
    neg_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, sub_zero] using b

theorem identification : OUUniquenessSpec.identification := by
  intro n κ μ hk sol M t ht
  obtain ⟨C,D,P⟩ := FourierPDE.equation hk sol M
  have f := fun ξ => formula (fun s => charFun (μ s : Measure (E n))) κ t ht ξ C D P
  refine ⟨f, ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (funext fun ξ => ?_))⟩
  exact (f ξ).trans (flowChar hk ht (μ 0) ξ).symm

end A056.OT.OUUniqueness
