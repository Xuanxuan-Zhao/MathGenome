import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Torus
import MathGenome.Internal.FourierSobolev.P102.Periodic.Localization

/-! Dirichlet kernels and symmetric Fourier partial sums on the period-one circle. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The symmetric sum of characters with frequencies from `-N` to `N`. -/
abbrev dirichletKernel : ℕ → AddCircle (1 : ℝ) → ℂ :=
  P102.Periodic.dirichletKernel 1

/-- The symmetric partial sum of the Fourier series of a circle representative. -/
abbrev partialSum : ℕ → (AddCircle (1 : ℝ) → ℂ) → AddCircle (1 : ℝ) → ℂ :=
  P102.Periodic.partialSum 1

theorem dirichletKernel_evalOne (N : ℕ) (x : Torus 1 1) :
    dirichletKernel N (evalOne 1 x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), mode 1 1 (fun _ => k) x := by
  simp only [dirichletKernel, P102.Periodic.dirichletKernel, P102.Periodic.frequencies, mode_one]

theorem partialSum_evalOne (N : ℕ) (f : AddCircle (1 : ℝ) → ℂ) (x : Torus 1 1) :
    partialSum N f (evalOne 1 x) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        coefficient 1 1 (f ∘ evalOne 1) (fun _ => k) * mode 1 1 (fun _ => k) x := by
  simp only [partialSum, P102.Periodic.partialSum, P102.Periodic.frequencies,
    coefficient_one, mode_one]

theorem dirichlet_convolution_exists (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) (N : ℕ) (x : AddCircle (1 : ℝ)) :
    Integrable (fun y => f (x - y) * dirichletKernel N y) AddCircle.haarAddCircle :=
  P102.Periodic.dirichlet_convolution_exists 1 f hf N x

theorem partialSum_eq_convolution (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f (AddCircle.haarAddCircle (T := 1))) (N : ℕ) (x : AddCircle (1 : ℝ)) :
    partialSum N f x = P102.Periodic.convolution 1 f (dirichletKernel N) x :=
  P102.Periodic.partialSum_eq_convolution 1 f hf N x

private theorem dirichletKernel_sine_quotient_on_interval (N : ℕ) (u : ℝ)
    (hlo : -(1 / 2) ≤ u) (hhi : u ≤ 1 / 2) (hu : u ≠ 0) :
    dirichletKernel N (u : AddCircle (1 : ℝ)) =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * u) / Real.sin (Real.pi * u) : ℝ) : ℂ) := by
  let v := 2 * Real.pi * u
  have hvlo : -Real.pi ≤ v := by
    dsimp [v]
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ u + 1 / 2 by linarith)]
  have hvhi : v ≤ Real.pi := by
    dsimp [v]
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1 / 2 - u by linarith)]
  have hv : v ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu
  have h := P102.Periodic.dirichletKernel_sine_quotient N v hvlo hvhi hv
  have hrescale : P102.Periodic.rescale 1 (2 * Real.pi) (u : AddCircle (1 : ℝ)) =
      (v : AddCircle (2 * Real.pi)) := by
    rw [P102.Periodic.rescale_formula, div_one]
  rw [← hrescale] at h
  simpa only [dirichletKernel, P102.Periodic.dirichletKernel, P102.Periodic.rescale_mode,
    show ((N : ℝ) + 1 / 2) * v = (2 * (N : ℝ) + 1) * Real.pi * u by dsimp [v]; ring,
    show v / 2 = Real.pi * u by dsimp [v]; ring] using h

/-- The sine quotient at every real representative outside the integers. -/
theorem dirichletKernel_sine_quotient (N : ℕ) (t : ℝ) (ht : t ∉ Set.range ((↑) : ℤ → ℝ)) :
    dirichletKernel N (t : AddCircle (1 : ℝ)) =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
  have hperiod : (0 : ℝ) < 1 := zero_lt_one
  let u := toIcoMod hperiod (-(1 / 2)) t
  let m := toIcoDiv hperiod (-(1 / 2)) t
  have ht_eq : t = u + (m : ℝ) := by
    simpa only [mul_one] using (toIcoMod_add_toIcoDiv_mul hperiod (-(1 / 2)) t).symm
  have hlo : -(1 / 2) ≤ u := left_le_toIcoMod hperiod (-(1 / 2)) t
  have hhi : u ≤ 1 / 2 := by
    have h : u < -(1 / 2) + 1 := toIcoMod_lt_right hperiod (-(1 / 2)) t
    linarith
  have hu : u ≠ 0 := by
    intro h
    exact ht ⟨m, by simpa only [h, zero_add] using ht_eq.symm⟩
  have hcircle : (t : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
    rw [ht_eq, AddCircle.coe_add, show (m : ℝ) = m • (1 : ℝ) by simp [zsmul_eq_mul],
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [hcircle, dirichletKernel_sine_quotient_on_interval N u hlo hhi hu]
  apply congrArg ((↑) : ℝ → ℂ)
  -- The numerator acquires the same sign as the denominator after an integer shift.
  rw [ht_eq,
    show (2 * (N : ℝ) + 1) * Real.pi * (u + (m : ℝ)) =
      ((2 * (N : ℝ) + 1) * Real.pi * u + (m : ℝ) * Real.pi) +
        (↑((N : ℤ) * m) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_pi,
    show Real.pi * (u + (m : ℝ)) = Real.pi * u + (m : ℝ) * Real.pi by ring,
    Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))]

end AN06.Fourier
