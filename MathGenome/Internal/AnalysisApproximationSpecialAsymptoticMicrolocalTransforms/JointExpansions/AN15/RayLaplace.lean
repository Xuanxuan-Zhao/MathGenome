import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GevreyData
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter Topology
namespace JointExpansions.AN15
noncomputable section

theorem rayLaplace :
  ∀ (B : ℂ → ℂ) (θ C K : ℝ), 0 ≤ K →
    (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℂ B (polarPoint t θ)) →
    (∀ t : ℝ, 0 ≤ t → ‖B (polarPoint t θ)‖ ≤ C * Real.exp (K * t)) →
    ∀ z : ℂ, z ≠ 0 → K < (Complex.exp (Complex.I * θ) / z).re →
    DirectionalSumConverges B θ z ∧
    IntegrableOn (fun t : ℝ => -(t : ℂ) * directionalKernel B θ z t) (Ici 0) volume ∧
    HasDerivAt (directionalSum B θ)
      (((∫ t in Ici (0 : ℝ), directionalKernel B θ z t) +
        (z⁻¹ * Complex.exp (Complex.I * θ)) *
          (∫ t in Ici (0 : ℝ), -(t : ℂ) * directionalKernel B θ z t)) *
        (-(z ^ 2)⁻¹ * Complex.exp (Complex.I * θ))) z := by
  intro B θ C K _ hB hg z hz hK
  let u := Complex.exp (Complex.I * θ)
  let w : ℂ → ℂ := fun y => y⁻¹ * u
  let F := fun (v : ℂ) (t : ℝ) => Complex.exp (-(t : ℂ) * v) * B (polarPoint t θ)
  let G := fun (v : ℂ) (t : ℝ) => -(t : ℂ) * F v t
  have heq (y : ℂ) : directionalKernel B θ y = F (w y) := by
    funext t
    unfold directionalKernel F w u polarPoint
    rw [div_eq_mul_inv, show -((t : ℂ) * Complex.exp (Complex.I * θ)) * y⁻¹ =
      -(t : ℂ) * (y⁻¹ * Complex.exp (Complex.I * θ)) by ring]
  change K < (u / z).re at hK
  rw [div_eq_mul_inv, mul_comm] at hK
  obtain ⟨a, ha, hw⟩ := exists_between hK
  have hs : {v : ℂ | a < v.re} ∈ 𝓝 (w z) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw
  have hc : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hg 0 le_rfl)
  have hcont (v : ℂ) : ContinuousOn (F v) (Ici 0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · fun_prop
    · exact (hB t ht).continuousAt.comp (f := fun x => polarPoint x θ)
        (by unfold polarPoint; fun_prop)
  have bound (t : ℝ) (ht : 0 ≤ t) (v : ℂ) (hv : a < v.re) :
      ‖F v t‖ ≤ Real.exp (-(a - K) * t) * C := by
    simp only [F, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc
      _ ≤ Real.exp (-(t * v.re)) * (C * Real.exp (K * t)) :=
        mul_le_mul_of_nonneg_left (hg t ht) (Real.exp_pos _).le
      _ = Real.exp (-(t * v.re) + K * t) * C := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        exact Real.exp_le_exp.mpr (by nlinarith)
  have hi : IntegrableOn (F (w z)) (Ici 0) := by
    have h : IntegrableOn (fun t => Real.exp (-(a - K) * t)) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (by linarith) _
    refine (Integrable.mul_const h C).mono' ((hcont _).aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact bound t ht _ hw
  have hd : IntegrableOn (G (w z)) (Ici 0) ∧
      HasDerivAt (fun v => ∫ t in Ici (0 : ℝ), F v t)
        (∫ t in Ici (0 : ℝ), G (w z) t) (w z) := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) (bound := fun t => t * Real.exp (-(a - K) * t) * C)
      hs (Eventually.of_forall fun v => (hcont v).aestronglyMeasurable measurableSet_Ici)
      hi ?_ ?_ ?_ ?_
    · exact (ContinuousOn.mul (f := fun t : ℝ => -(t : ℂ)) (by fun_prop)
        (hcont _)).aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      intro v hv
      change 0 ≤ t at ht
      dsimp only [G]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht, mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound t ht v hv) ht
    · apply Integrable.mul_const
      change IntegrableOn (fun t => t * Real.exp (-(a - K) * t)) (Ici 0)
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := 1) (p := 1) (by norm_num) (by norm_num) (sub_pos.mpr ha)
    · apply Eventually.of_forall
      intro t v _
      simpa [G, F, mul_assoc, mul_left_comm, mul_comm] using
        (((hasDerivAt_id' v).const_mul (-(t : ℂ))).cexp.mul_const (B (polarPoint t θ)))
  unfold DirectionalSumConverges directionalSum
  simp only [heq]
  refine ⟨⟨hz, hi⟩, hd.1, ?_⟩
  have hp := (hasDerivAt_id' (w z)).mul hd.2
  rw [one_mul] at hp
  exact hp.comp z ((hasDerivAt_inv hz).mul_const u)

end
end JointExpansions.AN15
