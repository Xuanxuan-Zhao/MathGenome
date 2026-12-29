import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_FEJER_MODES
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
namespace JointExpansions.AN13
open Periodic Complex
local notation "τ" => (2 * Real.pi)

/-- The vertical sides cancel for either orientation of the rectangle. -/
private theorem shiftIntegral (g : ℂ → ℂ) (ρ y : ℝ) (hy : |y| ≤ ρ)
    (hd : DifferentiableOn ℂ g {z | |z.im| ≤ ρ})
    (hp : ∀ z : ℂ, |z.im| ≤ ρ → g (z + ↑τ) = g z) :
    (∫ x : ℝ in 0..τ, g x) = ∫ x : ℝ in 0..τ, g (x + y * I) := by
  have hb (t : ℝ) (ht : t ∈ Set.uIcc 0 y) : |t| ≤ ρ := by
    rw [Set.mem_uIcc] at ht
    rw [abs_le] at hy ⊢
    rcases ht with h | h <;> constructor <;> linarith [h.1, h.2]
  have hv : (∫ t : ℝ in 0..y, g (↑τ + t * I)) = ∫ t : ℝ in 0..y, g (t * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change g (↑τ + t * I) = g (t * I)
    rw [add_comm]
    exact hp _ (by simpa using hb t ht)
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    (↑τ + y * I) (hd.mono (by
      intro z hz
      apply hb
      simpa using hz.2))
  simp only [zero_re, zero_im, add_re, add_im, ofReal_re, ofReal_im, mul_I_re,
    mul_I_im, neg_zero, add_zero, zero_add, ofReal_zero, zero_mul, hv,
    add_sub_cancel_right, sub_eq_zero] at h
  exact h

private theorem stripBound (f : C(Periodic.Circle, ℂ)) (F : ℂ → ℂ) (ρ M : ℝ)
    (hr : 0 < ρ) (hf : ∀ x : ℝ, F x = f x)
    (hd : DifferentiableOn ℂ F {z | |z.im| ≤ ρ})
    (hp : ∀ z : ℂ, |z.im| ≤ ρ → F (z + ↑τ) = F z)
    (he : ∀ z : ℂ, |z.im| = ρ → ‖F z‖ ≤ M) (k : ℤ) :
    ‖coefficient f k‖ ≤ M * Real.exp (-ρ * |(k : ℝ)|) := by
  obtain ⟨y, hy, hk⟩ : ∃ y : ℝ, |y| = ρ ∧ (k : ℝ) * y = -ρ * |(k : ℝ)| := by
    rcases le_total 0 (k : ℝ) with h | h
    · exact ⟨-ρ, by simp [abs_of_pos hr], by rw [abs_of_nonneg h, mul_comm]⟩
    · exact ⟨ρ, abs_of_pos hr, by rw [abs_of_nonpos h]; ring⟩
  let g := fun z : ℂ => exp (I * ((-k : ℤ) : ℂ) * z) * F z
  have hg : DifferentiableOn ℂ g {z | |z.im| ≤ ρ} :=
    DifferentiableOn.mul (by fun_prop) hd
  have gp (z : ℂ) (hz : |z.im| ≤ ρ) : g (z + ↑τ) = g z := by
    unfold g
    rw [hp z hz, mul_add, exp_add, ← mode_coe, AddCircle.coe_period]
    simp [mode, P102.Periodic.mode]
  have hc : coefficient f k = (1 / τ) • ∫ x : ℝ in 0..τ, g x := by
    rw [coefficient, P102.Periodic.coefficient_eq_fourierCoeff, fourierCoeff_eq_intervalIntegral _ _ 0,
      zero_add]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    change mode (-k) x * f x = g x
    unfold g
    rw [mode_coe, hf]
  have hn (x : ℝ) : ‖g (x + y * I)‖ ≤ M * Real.exp (-ρ * |(k : ℝ)|) := by
    unfold g
    rw [norm_mul, norm_exp, mul_comm]
    have hreal : (I * ((-k : ℤ) : ℂ) * (x + y * I)).re = -ρ * |(k : ℝ)| := by
      simp [mul_re, mul_im, ← hk]
    rw [hreal]
    exact mul_le_mul_of_nonneg_right (he _ (by simpa using hy)) (Real.exp_pos _).le
  have ht : 0 < τ := by positivity
  rw [hc, shiftIntegral g ρ y hy.le hg gp, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / τ)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hn x))
    (by positivity : 0 ≤ 1 / τ)).trans ?_
  rw [sub_zero, abs_of_pos ht]
  exact le_of_eq (by field_simp)

/-- Exponential decay and absolute Fourier reconstruction. Holomorphy on a
 neighborhood suffices by restriction to the closed strip. -/
theorem stripDecay :
  ∀ (f : C(Periodic.Circle, ℂ)) (F : ℂ → ℂ) (ρ M : ℝ), 0 < ρ →
    (∀ x : ℝ, F x = f x) →
    DifferentiableOn ℂ F {z | |z.im| ≤ ρ} →
    (∀ z : ℂ, |z.im| ≤ ρ → F (z + ↑(2 * Real.pi)) = F z) →
    (∀ z : ℂ, |z.im| = ρ → ‖F z‖ ≤ M) →
    (∀ k : ℤ, ‖coefficient f k‖ ≤ M * Real.exp (-ρ * |(k : ℝ)|)) ∧
    Summable (fun k : ℤ => ‖coefficient f k‖) ∧
    ∀ x : Periodic.Circle, HasSum (fun k : ℤ => coefficient f k * mode k x) (f x) := by
  intro f F ρ M hr hf hd hp he
  have bound := stripBound f F ρ M hr hf hd hp he
  have geom : Summable (fun n : ℕ => M * Real.exp (-ρ * n)) := by
    have h := (summable_geometric_of_lt_one (Real.exp_pos (-ρ)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))).mul_left M
    simp_rw [mul_comm (-ρ), Real.exp_nat_mul]
    exact h
  have major : Summable (fun k : ℤ => M * Real.exp (-ρ * |(k : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using geom
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) bound major
  refine ⟨bound, hs, ?_⟩
  have eq : coefficient f = fourierCoeff f :=
    funext (P102.Periodic.coefficient_eq_fourierCoeff τ f)
  rw [eq] at hs ⊢
  exact has_pointwise_sum_fourier_series_of_summable (f := f) hs.of_norm

end JointExpansions.AN13
