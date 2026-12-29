import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_LOG_SOBOLEV

open MeasureTheory ProbabilityTheory JointAnalysis.AN08
noncomputable section
namespace A056.OT.GaussianKernel

theorem byParts : GaussianKernelSpec.byParts := by
  intro n i ψ hψ hc
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hpos := (norm_nonneg _).trans (hC 0)
  exact gaussianByParts i ψ hψ (expGrowth_normalConditions ψ hψ
    (boundedDeriv_growth ψ C hψ hpos hC).2 i)

theorem secondMoment : GaussianKernelSpec.secondMoment := by
  intro n m q
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have h := (centeredGaussian_moments (stdGaussian_centered n)).2.2.1
  have hg : MemLp (id : E n → E n) 2 (stdGaussian (E n)) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr h
  have ha : MemLp (fun g : E n => m + Real.sqrt q • g) 2 (stdGaussian (E n)) := (memLp_const m).add (hg.const_smul (Real.sqrt q))
  exact (memLp_two_iff_integrable_sq_norm (f := fun g : E n => m + Real.sqrt q • g) (by fun_prop)).mp ha

theorem density : GaussianKernelSpec.density := by
  intro n m q hq
  have hr := Real.sqrt_pos.mpr hq
  let T := fun g : E n => m + Real.sqrt q • g
  let f := fun x : E n => ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
    Real.exp (-‖x - m‖ ^ 2 / (2 * q)))
  have hT : Measurable T := by unfold T; fun_prop
  have hf : Measurable f := by unfold f; fun_prop
  have hv : (volume : Measure (E n)).map T =
      ENNReal.ofReal ((Real.sqrt q ^ n)⁻¹) • (volume : Measure (E n)) := by
    change Measure.map ((fun x : E n => m + x) ∘ (fun x => Real.sqrt q • x)) volume = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul _ hr.ne', Measure.map_smul _ (by fun_prop),
      map_add_left_eq_self, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  have hscale (x : E n) :
      -‖T x - m‖ ^ 2 / (2 * q) = -‖x‖ ^ 2 / 2 := by
    unfold T
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow,
      Real.sq_sqrt hq.le]
    field_simp
  have hpow : q ^ (-(n : ℝ) / 2) = (Real.sqrt q ^ n)⁻¹ := by
    rw [show -(n : ℝ) / 2 = -((1/2 : ℝ) * n) by ring, Real.rpow_neg hq.le,
      Real.rpow_mul_natCast hq.le, Real.sqrt_eq_rpow]
  calc
    _ = ((volume : Measure (E n)).map T).withDensity f := by
      rw [stdGaussian_density]
      ext s hs
      rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs),
        withDensity_apply _ hs, setLIntegral_map hs hf hT]
      simp only [f, hscale]
    _ = _ := by
      rw [hv, withDensity_smul_measure, ← withDensity_smul _ hf]
      congr 1
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, f, ← ENNReal.ofReal_mul (by positivity :
        0 ≤ (Real.sqrt q ^ n)⁻¹), Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hq.le, hpow]
      congr 1
      ring

end A056.OT.GaussianKernel
