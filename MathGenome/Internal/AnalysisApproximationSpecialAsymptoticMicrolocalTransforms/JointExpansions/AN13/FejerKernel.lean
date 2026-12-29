import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.FourierSobolev.P102.Periodic.FejerRecovery

noncomputable section
open MeasureTheory Filter Topology

namespace JointExpansions.AN13.FejerKernel
open JointExpansions.AN13.Periodic
local notation "𝕋" => Periodic.Circle
local notation "τ" => (2 * Real.pi)

abbrev kernel := P102.Periodic.fejerKernel τ
abbrev mean := P102.Periodic.fejerMean τ

theorem angular (n : ℕ) (t : ℝ) :
    kernel n (t : 𝕋) = ((1 / (n + 1 : ℝ) * ‖∑ j ∈ Finset.range (n + 1),
      Complex.exp (Complex.I * (j : ℂ) * t)‖ ^ 2 : ℝ) : ℂ) :=
  P102.Periodic.fejerKernel_angular_square n t

theorem nonnegative (n : ℕ) (x : 𝕋) :
    (kernel n x).im = 0 ∧ 0 ≤ (kernel n x).re :=
  P102.Periodic.fejerKernel_positive τ n x

theorem mass (n : ℕ) : (∫ x, kernel n x ∂haar) = 1 :=
  P102.Periodic.fejerKernel_mass τ n

theorem expansion (n : ℕ) (x : 𝕋) :
    kernel n x = ∑ k ∈ frequencies n,
      ((1 - (k.natAbs : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) * mode k x :=
  P102.Periodic.fejerKernel_expansion τ n x

theorem convolution_eq (f : 𝕋 → ℂ) (hf : Integrable f haar) (n : ℕ) (x : 𝕋) :
    Integrable (fun y => f (x - y) * kernel n y) haar ∧
    mean n f x = convolution f (kernel n) x :=
  P102.Periodic.fejerMean_eq_convolution τ f hf n x

theorem concentration (δ : ℝ) (hδ : 0 < δ) (_hπ : δ < Real.pi) :
    Tendsto (fun n => ∫ x in {x : 𝕋 | δ ≤ dist x 0}, (kernel n x).re ∂haar) atTop (𝓝 0) := by
  rw [show {x : 𝕋 | δ ≤ dist x 0} = (Metric.ball (0 : 𝕋) δ)ᶜ by
    ext x
    simp [Metric.mem_ball]]
  exact P102.Periodic.fejerKernel_concentration τ _ (Metric.ball_mem_nhds _ hδ)

theorem pointwise (f : 𝕋 → ℂ) (hf : Integrable f haar) (x : 𝕋) (hx : ContinuousAt f x) :
    Tendsto (fun n => mean n f x) atTop (𝓝 (f x)) := by
  have ht : Tendsto (fun y : 𝕋 => x - y) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun y : 𝕋 => x - y) := continuous_const.sub continuous_id
    simpa only [sub_zero] using hc.tendsto 0
  have hm : Tendsto (fun n => ∫ y in Set.univ, (kernel n y).re ∂haar) atTop (𝓝 1) := by
    simp only [Measure.restrict_univ, kernel, P102.Periodic.fejerKernel_re_mass]
    exact tendsto_const_nhds
  have h := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ := haar) (φ := fun n y => (kernel n y).re) (g := fun y => f (x - y))
    (x₀ := (0 : 𝕋)) MeasurableSet.univ (by simp) (measure_ne_top _ _)
    (Eventually.of_forall fun n y => (nonnegative n y).2)
    (P102.Periodic.fejerKernel_uniform_off_neighborhood τ) hm
    (Eventually.of_forall fun n =>
      (P102.Periodic.fejerKernel_integrable τ n).re.aestronglyMeasurable)
    (hf.comp_sub_left x) (hx.tendsto.comp ht)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change _ = mean n f x
  rw [(convolution_eq f hf n x).2, convolution, P102.Periodic.convolution]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change (kernel n y).re • f (x - y) = f (x - y) * kernel n y
  rw [Complex.real_smul, mul_comm]
  rfl

private theorem coefficient_sum (n : ℕ) (a : ℤ → ℂ) (k : ℤ) :
    coefficient (fun x => ∑ j ∈ frequencies n, a j * mode j x) k =
      if k ∈ frequencies n then a k else 0 := by
  let g : ℤ → 𝕋 → ℂ := fun j x => a j * mode j x
  have hi (j : ℤ) (_ : j ∈ frequencies n) : Integrable (g j) haar :=
    (continuous_const.mul (mode j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun x => ∑ j ∈ frequencies n, a j * mode j x) =
      ∑ j ∈ frequencies n, g j := by
    funext x
    simp only [Finset.sum_apply, g]
  rw [he, coefficient, P102.Periodic.coefficient_eq_fourierCoeff,
    fourierCoeff.sum _ _ hi, Finset.sum_apply]
  simp [-fourier_apply, g, mode, P102.Periodic.mode, fourierCoeff.const_mul, fourierCoeff_fourier,
    Pi.single_apply]

theorem coefficients (n : ℕ) (k : ℤ) : coefficient (kernel n) k =
    (max 0 (1 - (k.natAbs : ℝ) / (n + 1 : ℝ)) : ℝ) := by
  rw [funext (expansion n), coefficient_sum]
  have hp : 0 < (n : ℝ) + 1 := by positivity
  simp only [frequencies, P102.Periodic.frequencies, Finset.mem_Icc]
  split
  · next h =>
      have hk : k.natAbs ≤ n + 1 := by omega
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hk)))]
  · next h =>
      have hk : n + 1 ≤ k.natAbs := by omega
      rw [max_eq_left (sub_nonpos.mpr ((one_le_div hp).mpr (by exact_mod_cast hk))),
        Complex.ofReal_zero]

end JointExpansions.AN13.FejerKernel
