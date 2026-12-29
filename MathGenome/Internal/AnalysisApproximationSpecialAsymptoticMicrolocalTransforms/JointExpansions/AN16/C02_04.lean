import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.DiniInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.VerticalIntegral

open MeasureTheory Set Filter Complex Topology
namespace JointExpansions.AN16

theorem fourierDini : Expected.fourierDini := by
  rintro g u a b hg ⟨δ, hd, h⟩
  simpa only [fourier, ofReal_mul, ← mul_assoc] using diniInverse g u a b δ hg hd h

private theorem verticalLimit (c : ℝ) (H : ℂ → ℂ) (k : ℝ → ℂ) (w z : ℂ)
    (hk : Tendsto (fun R : ℝ => (2 * (Real.pi : ℂ))⁻¹ * ∫ ξ in -R..R, k ξ)
      atTop (𝓝 z))
    (he : ∀ ξ : ℝ, H (c + I*ξ) = k ξ / w) :
    Tendsto (fun R => truncatedVerticalIntegral c R H) atTop (𝓝 (z / w)) := by
  apply (hk.div_const w).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hr
  unfold truncatedVerticalIntegral Specs.JointExpansions.AN16.truncatedVerticalIntegral
  simp only [he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hr), intervalIntegral.integral_div,
    mul_div_assoc]

private theorem laplaceLimit (c t : ℝ) (f : ℝ → ℂ) (a b : ℂ)
    (hf : LaplaceMem c 1 f)
    (h : DiniAt ((Ioi 0).indicator (laplaceWeight c f)) t a b) :
    Tendsto (fun R => truncatedVerticalIntegral c R (fun s => exp (s*t) * laplace f s))
      atTop (𝓝 (((a+b)/2) / ↑(Real.exp (-c*t)))) := by
  have hg : Integrable ((Ioi 0).indicator (laplaceWeight c f)) :=
    memLp_one_iff_integrable.mp ((zeroExtension c 1 f).trans_lt hf.2.2.2)
  refine verticalLimit c _ _ _ _ (fourierDini _ t a b hg h) ?_
  intro ξ
  rw [laplaceFourierLine c ξ f hf, ofReal_exp, div_eq_mul_inv, ← exp_neg]
  push_cast
  rw [mul_right_comm, ← exp_add]
  ring_nf

theorem laplaceDini : Expected.laplaceDini := by
  intro c t f a b hf _ h
  exact laplaceLimit c t f a b hf h

theorem laplaceDiniZero : Expected.laplaceDiniZero := by
  rintro c f b hf ⟨δ, hd, h⟩
  have h0 : DiniAt ((Ioi 0).indicator (laplaceWeight c f)) 0 0 b := by
    refine ⟨δ, hd, h.congr_fun ?_ measurableSet_Ioc⟩
    intro v hv
    have hp : 0 < v := hv.1
    simp [hp, not_lt.mpr (neg_nonpos.mpr hp.le)]
  simpa [truncatedVerticalIntegral] using laplaceLimit c 0 f 0 b hf h0

theorem mellinDini : Expected.mellinDini := by
  intro c x f a b hf hx h
  let g := fun u : ℝ => Real.exp (c*u) • f (Real.exp u)
  have hg : Integrable g :=
    memLp_one_iff_integrable.mp ((logSubstitution c 1 f).trans_lt hf.2.2.2)
  let k := fun ξ : ℝ => exp (I * (Real.log x : ℂ) * ξ) * fourier g ξ
  have hk : Tendsto (fun R : ℝ => (2 * (Real.pi : ℂ))⁻¹ * ∫ ξ in -R..R, k (-ξ))
      atTop (𝓝 ((a+b)/2)) := by
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
    exact fourierDini g _ a b hg h
  refine verticalLimit c _ _ _ _ hk ?_
  intro ξ
  dsimp only [k, g]
  rw [mellinFourierLine c ξ f hf, (powerConvention x hx _).1,
    Real.rpow_def_of_pos hx, ofReal_exp, div_eq_mul_inv, ← exp_neg]
  push_cast
  rw [mul_right_comm, ← exp_add]
  ring_nf

end JointExpansions.AN16
