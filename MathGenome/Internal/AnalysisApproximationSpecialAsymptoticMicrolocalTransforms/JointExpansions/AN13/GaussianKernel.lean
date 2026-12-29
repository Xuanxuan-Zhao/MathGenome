import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GaussianKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D04_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D04_PEANO
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SobolevPrimitives
import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.GaussianRemainder

open MeasureTheory Polynomial Set NumAnalysis206.Quadrature NumAnalysis206.Approximation
namespace JointExpansions.AN13.Quadrature

private theorem errorMap {a b : ℝ} (hab : a < b) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ.support ⊆ Icc a b) {n : ℕ} (q : Rule n) (hx : ∀ i, q.node i ∈ Icc a b) :
    ∃ L : IntervalSpace a b →L[ℝ] ℝ, ∀ (F : IntervalSpace a b) (f : ℝ → ℝ),
      (∀ y : Icc a b, F y = f y) → L F = Spec.integral μ f - Spec.evaluate q f := by
  have hi (F : IntervalSpace a b) :
      Integrable (fun t => F (projIcc a b hab.le t)) μ :=
    integrable_of_continuousOn_support_interval μ hs
      (F.continuous.comp continuous_projIcc).continuousOn
  let I : IntervalSpace a b →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∫ t, F (projIcc a b hab.le t) ∂μ
      map_add' := fun F G => integral_add (hi F) (hi G)
      map_smul' := fun c F => integral_const_mul c (fun t => F (projIcc a b hab.le t)) }
  let J := I.mkContinuous (μ.real univ) (by
    intro F
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (f := fun t => F (projIcc a b hab.le t))
      (Filter.Eventually.of_forall fun t => F.norm_coe_le_norm _))
  refine ⟨J - ∑ i, q.weight i • ContinuousMap.evalCLM ℝ (⟨q.node i, hx i⟩ : Icc a b), ?_⟩
  intro F f hf
  have he : (∫ t, F (projIcc a b hab.le t) ∂μ) = ∫ t, f t ∂μ := by
    apply integral_congr_ae
    filter_upwards [μ.support_mem_ae] with t ht
    rw [hf, projIcc_of_mem hab.le (hs ht)]
  simp [J, I, he, Spec.integral, Spec.evaluate]
  simp [hf]

private theorem kernelSignMass {a b c : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (K : ℝ → ℝ) (hK : Continuous K)
    (test : ∀ g : ℝ → ℝ, Continuous g →
      ∃ ξ ∈ Icc a b, (∫ t in a..b, K t * g t) = g ξ * c) :
    (∀ t ∈ Icc a b, 0 ≤ K t) ∧ (∫ t in Icc a b, K t) = c := by
  constructor
  · intro t ht
    by_contra! h
    let g := fun y => max (-K y) 0
    have hg : Continuous g := hK.neg.max continuous_const
    obtain ⟨ξ, _, he⟩ := test g hg
    have hn : 0 ≤ g ξ * c := mul_nonneg (le_max_right _ _) hc
    have hl := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (hK.mul hg).continuousOn (continuousOn_const (c := (0 : ℝ)))
      (by
        intro y _
        change K y * max (-K y) 0 ≤ 0
        rcases le_total (K y) 0 with hy | hy
        · exact mul_nonpos_of_nonpos_of_nonneg hy (le_max_right _ _)
        simp [max_eq_right (neg_nonpos.mpr hy)])
      ⟨t, ht, mul_neg_of_neg_of_pos h (lt_max_of_lt_left (neg_pos.mpr h))⟩
    change (∫ y in a..b, K y * g y) < ∫ _ in a..b, (0 : ℝ) at hl
    rw [he, intervalIntegral.integral_zero] at hl
    exact hn.not_gt hl
  · obtain ⟨ξ, _, he⟩ := test (fun _ => 1) continuous_const
    simpa only [mul_one, one_mul, intervalIntegral.integral_of_le hab.le,
      Measure.restrict_congr_set Ioc_ae_eq_Icc] using he

theorem gaussian_kernel : Spec.gaussianKernel := by
  intro μ _ n hn hm hp a b hab hs π hπ x hx hroot
  have hG := (JointExpansions.AN13.Quadrature.gaussian_quadrature μ n hn hm hp).1
  have hr : 2 ≤ 2*n := by omega
  let q : Rule n := ⟨x, NumAnalysis206.Quadrature.Specs.gaussianWeightValue μ x⟩
  have hnodes : ∀ i, q.node i ∈ Icc a b := by
    obtain ⟨z, _, _, hz, _, hl⟩ := orthogonal_roots μ n hn hm hG π hπ
    intro i
    obtain ⟨j, hj⟩ := (hz (x i)).mp (hroot i)
    obtain ⟨l, hl', r, hr', h₁, h₂⟩ := hl j
    change x i ∈ Icc a b
    rw [← hj]
    exact ⟨(hs hl').1.trans h₁.le, h₂.le.trans (hs hr').2⟩
  obtain ⟨L, hL⟩ := errorMap hab μ hs q hnodes
  have ha : AnnihilatesPolynomials L (2*n) := by
    intro p hdeg
    rw [hL _ (fun y => p.eval y) (fun _ => rfl), sub_eq_zero]
    apply gaussian_exactness μ n hn hm π hπ x hx hroot p
    by_cases h : p = 0
    · simp [h]
    have := (natDegree_lt_iff_degree_lt h).mpr hdeg
    omega
  obtain ⟨hk, hrep, _⟩ := classicalPeano L hab hr ha
  have eqK : (fun t => Spec.integral μ (fun y => Sobolev.kernel (2*n) y t) -
      Spec.evaluate q (fun y => Sobolev.kernel (2*n) y t)) = peanoKernel L (2*n) := by
    funext t
    symm
    apply hL (peanoSlice (2*n) t)
    intro y
    rw [Sobolev.kernel, ite_eq_right (show 2*n ≠ 1 by omega)]
    rfl
  intro Q K
  change K = peanoKernel L (2*n) at eqK
  rw [eqK]
  refine kernelSignMass hab ?_ _ hk ?_
  · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  intro g hg
  have hi : MemLp g 1 (volume.restrict (Icc a b)) :=
    memLp_one_iff_integrable.mpr hg.continuousOn.integrableOn_Icc
  obtain ⟨f, _, _, hf⟩ := Sobolev.realization hab (2*n-1) le_rfl hi
  specialize hf hg.continuousOn
  rw [show 2*n-1+1 = 2*n by omega] at hf
  have hD := jet_of_contDiff hab hf.1
  obtain ⟨ξ, hξ, he⟩ := (gaussian_remainder μ n hn hm hG a b hs f _ hD π hπ x hx hroot).1
  refine ⟨ξ, hξ, ?_⟩
  have e := hrep hD
  rw [hL _ f (fun _ => rfl)] at e
  rw [← hf.2 hξ]
  trans ∫ t in a..b, peanoKernel L (2*n) t * iteratedDerivWithin (2*n) f (Icc a b) t
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab.le]
    intro t ht
    exact congrArg (peanoKernel L (2*n) t * ·) (hf.2 ht).symm
  rw [← e]
  exact he.trans (by ring)

end JointExpansions.AN13.Quadrature
