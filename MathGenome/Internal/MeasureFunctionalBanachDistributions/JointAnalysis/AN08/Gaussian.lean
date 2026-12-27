import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

abbrev centeredGaussianLaw {n : ℕ} (μ : Measure (E n)) := IsCenteredGaussianLaw μ

theorem map_pi_stdGaussian (n : ℕ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) =
      stdGaussian (E n) := map_pi_eq_stdGaussian

theorem stdGaussian_centered (n : ℕ) : IsCenteredGaussianLaw (stdGaussian (E n)) :=
  ⟨n, ContinuousLinearMap.id ℝ _, Measure.map_id.symm⟩

theorem centeredGaussian_moments {n : ℕ} {μ : Measure (E n)} (h : IsCenteredGaussianLaw μ) :
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ Integrable (fun x => ‖x‖ ^ 2) μ ∧
    (∫ x, x ∂μ) = 0 := by
  obtain ⟨m, A, rfl⟩ := h
  refine ⟨inferInstance, IsGaussian.integrable_id, (memLp_two_iff_integrable_sq_norm (f := id) (by fun_prop)).mp IsGaussian.memLp_two_id, ?_⟩
  rw [integral_map A.continuous.aemeasurable (by fun_prop),
    A.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

private theorem pi_normal_density (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
    volume.withDensity (fun x : Fin n → ℝ =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal _ _).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

private theorem pdf_prod {n : ℕ} (x : Fin n → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (x i) =
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]
  rw [show -(n : ℝ) / 2 = -(1/2 : ℝ) * n by ring,
    Real.rpow_mul_natCast (by positivity), Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

theorem stdGaussian_density (n : ℕ) :
    stdGaussian (E n) = volume.withDensity (fun x : E n =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
  have hp := PiLp.volume_preserving_toLp (Fin n)
  rw [← map_pi_stdGaussian, pi_normal_density]
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, ← hp.map_eq, setLIntegral_map hs (by fun_prop) hp.measurable]
  simp_rw [pdf_prod]

end JointAnalysis.AN08
