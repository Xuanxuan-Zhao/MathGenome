import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.DirichletSums
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel
import MathGenome.Internal.FourierSobolev.P102.Periodic.PoissonNormRecovery

/-! Poisson and Fejér summation on the period-one circle. -/

noncomputable section

open Filter MeasureTheory

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The rational Poisson kernel on the circle of period one. -/
abbrev poissonKernel : ℝ → AddCircle (1 : ℝ) → ℝ :=
  P102.Periodic.poissonKernel 1

/-- The integer-frequency Abel series, with natural exponents on its radial weights. -/
abbrev abelMean : ℝ → (AddCircle (1 : ℝ) → ℂ) → AddCircle (1 : ℝ) → ℂ :=
  P102.Periodic.abelMean 1

theorem poissonKernel_formula (r t : ℝ) :
    poissonKernel r (t : AddCircle (1 : ℝ)) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2) := by
  simpa only [div_one] using P102.Periodic.poisson_formula 1 r t

theorem poissonKernel_nonnegative (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (t : AddCircle (1 : ℝ)) : 0 ≤ poissonKernel r t :=
  P102.Periodic.poisson_nonneg 1 hr hr1 t

theorem poissonKernel_mass (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Integrable (poissonKernel r) AddCircle.haarAddCircle ∧
    (∫ t, poissonKernel r t ∂AddCircle.haarAddCircle) = 1 :=
  P102.Periodic.poisson_kernel_mass 1 r hr hr1

/-- Both the Poisson series and its series of absolute values converge uniformly. -/
theorem poissonKernel_series (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    (∀ t : AddCircle (1 : ℝ), Summable (fun k : ℤ => ‖(r ^ k.natAbs : ℂ) * fourier k t‖)) ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun t : AddCircle (1 : ℝ) => ∑ k ∈ s, ‖(r ^ k.natAbs : ℂ) * fourier k t‖)
      (fun t => ∑' k : ℤ, ‖(r ^ k.natAbs : ℂ) * fourier k t‖) atTop ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun t : AddCircle (1 : ℝ) => ∑ k ∈ s, (r ^ k.natAbs : ℂ) * fourier k t)
      (fun t => (poissonKernel r t : ℂ)) atTop :=
  P102.Periodic.poisson_kernel_series 1 r hr hr1

/-- For an integrable input, both the Abel series and its series of absolute
values converge uniformly on the circle. -/
theorem abelMean_series (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (f : AddCircle (1 : ℝ) → ℂ) (hf : Integrable f AddCircle.haarAddCircle) :
    (∀ x : AddCircle (1 : ℝ), Summable (fun k : ℤ =>
      ‖(r ^ k.natAbs : ℂ) * P102.Periodic.coefficient 1 f k * fourier k x‖)) ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun x : AddCircle (1 : ℝ) =>
        ∑ k ∈ s, ‖(r ^ k.natAbs : ℂ) * P102.Periodic.coefficient 1 f k * fourier k x‖)
      (fun x => ∑' k : ℤ, ‖(r ^ k.natAbs : ℂ) * P102.Periodic.coefficient 1 f k * fourier k x‖)
      atTop ∧
    TendstoUniformly
      (fun s : Finset ℤ => fun x : AddCircle (1 : ℝ) =>
        ∑ k ∈ s, (r ^ k.natAbs : ℂ) * P102.Periodic.coefficient 1 f k * fourier k x)
      (abelMean r f) atTop :=
  P102.Periodic.abel_series 1 r hr hr1 f hf

theorem abelMean_eq_convolution (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (f : AddCircle (1 : ℝ) → ℂ) (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    Integrable (fun t => f (x - t) * (poissonKernel r t : ℂ)) AddCircle.haarAddCircle ∧
    abelMean r f x = P102.Periodic.convolution 1 f (fun t => (poissonKernel r t : ℂ)) x :=
  P102.Periodic.abel_convolution 1 r hr hr1 f hf x

/-- Evaluating the Abel mean of mode `k` at zero extracts the corresponding
Fourier coefficient of the kernel. -/
theorem poissonKernel_coefficient (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (k : ℤ) :
    P102.Periodic.coefficient 1 (fun t => (poissonKernel r t : ℂ)) k =
      (r ^ k.natAbs : ℂ) := by
  let e : C(AddCircle (1 : ℝ), ℂ) := fourier k
  have he : Integrable e (AddCircle.haarAddCircle (T := 1)) :=
    e.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have habel : abelMean r e 0 = (r ^ k.natAbs : ℂ) := by
    simp only [abelMean, P102.Periodic.abelMean, P102.Periodic.coefficient_eq_fourierCoeff,
      e, fourierCoeff_fourier, P102.Periodic.mode, fourier_eval_zero, mul_one]
    rw [tsum_eq_single k]
    · simp
    · intro j hj
      simp [hj]
  calc
    P102.Periodic.coefficient 1 (fun t => (poissonKernel r t : ℂ)) k =
        P102.Periodic.convolution 1 e (fun t => (poissonKernel r t : ℂ)) 0 := by
      unfold P102.Periodic.coefficient P102.Periodic.convolution
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        simp only [e, zero_sub, P102.Periodic.mode, fourier_apply, smul_neg, fourier_neg']
        exact mul_comm _ _
    _ = abelMean r e 0 := (abelMean_eq_convolution r hr hr1 e he 0).2.symm
    _ = (r ^ k.natAbs : ℂ) := habel

/-- The finite Cesàro average of the inherited symmetric partial sums is
convolution with the inherited norm-square Fejér kernel. -/
theorem fejer_cesaro_eq_convolution (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) (N : ℕ) (x : AddCircle (1 : ℝ)) :
    Integrable (fun t => f (x - t) * fejerKernel N t) AddCircle.haarAddCircle ∧
    (N + 1 : ℂ)⁻¹ * (∑ j ∈ Finset.range (N + 1), partialSum j f x) =
      P102.Periodic.convolution 1 f (fejerKernel N) x := by
  obtain ⟨hi, hc⟩ := P102.Periodic.fejerMean_eq_convolution 1 f hf N x
  exact ⟨hi, (P102.Periodic.fejerMean_cesaro 1 N f x).symm.trans hc⟩

end AN06.Fourier
