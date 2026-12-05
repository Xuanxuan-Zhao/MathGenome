import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Tactic.Ring

/-!
# Euclidean Fourier conventions

The native Euclidean structures and Fourier operators, with coordinate
formulas and normalization lemmas for scalar complex functions.
-/

open MeasureTheory
open scoped FourierTransform

namespace AN06.Fourier

noncomputable section

abbrev Euclidean := Specs.AN06.Fourier.Euclidean
abbrev Schwartz := Specs.AN06.Fourier.Schwartz
abbrev L2 := Specs.AN06.Fourier.L2

abbrev coordinateBasis (d : ℕ) := Specs.AN06.Fourier.coordinateBasis d

abbrev dot {d : ℕ} (x y : Euclidean d) : ℝ := Specs.AN06.Fourier.dot x y

/-- The negative-phase transform on complex functions. -/
abbrev integralFourier {d : ℕ} (f : Euclidean d → ℂ) : Euclidean d → ℂ :=
  Specs.AN06.Fourier.integralFourier f

/-- The positive-phase transform on complex functions. -/
abbrev integralFourierInv {d : ℕ} (g : Euclidean d → ℂ) : Euclidean d → ℂ :=
  Specs.AN06.Fourier.integralFourierInv g

/-- The continuous complex-linear Fourier equivalence on Schwartz space. -/
abbrev schwartzFourier (d : ℕ) := Specs.AN06.Fourier.schwartzFourier d

/-- The complex-linear isometric Fourier equivalence on native Lebesgue L². -/
abbrev l2Fourier (d : ℕ) := Specs.AN06.Fourier.l2Fourier d

variable {d : ℕ}

theorem coordinateBasis_apply (j : Fin d) :
    coordinateBasis d j = EuclideanSpace.single j 1 :=
  EuclideanSpace.basisFun_apply (Fin d) ℝ j

theorem dot_coordinateBasis (x : Euclidean d) (j : Fin d) :
    dot x (coordinateBasis d j) = x j :=
  EuclideanSpace.inner_basisFun_real (Fin d) x j

theorem dot_eq_sum (x y : Euclidean d) : dot x y = ∑ j, x j * y j := by
  change inner ℝ x y = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem norm_eq_sqrt_sum (x : Euclidean d) : ‖x‖ = Real.sqrt (∑ j, (x j) ^ 2) := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]

theorem coordinates_measurePreserving (d : ℕ) :
    MeasurePreserving (fun x : Euclidean d => (fun j : Fin d => x j))
      volume (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) := by
  rw [← volume_pi]
  exact PiLp.volume_preserving_ofLp (Fin d)

theorem integralFourier_apply (f : Euclidean d → ℂ) (ξ : Euclidean d) :
    integralFourier f ξ =
      ∫ x, f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) ∂volume := by
  change 𝓕 f ξ = _
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [smul_eq_mul, mul_comm (Complex.exp _) (f x)]
  congr 2
  change ((↑(-2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I) =
    -2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℝ)
  push_cast
  ring

theorem integralFourierInv_apply (g : Euclidean d → ℂ) (x : Euclidean d) :
    integralFourierInv g x =
      ∫ ξ, g ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) ∂volume := by
  change 𝓕⁻ g x = _
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [smul_eq_mul, mul_comm (Complex.exp _) (g ξ)]
  congr 2
  change ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) =
    2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x ξ : ℝ)
  rw [real_inner_comm ξ x]
  push_cast
  ring

theorem schwartzFourier_apply (f : Schwartz d) (ξ : Euclidean d) :
    schwartzFourier d f ξ = integralFourier (f : Euclidean d → ℂ) ξ :=
  congrFun (SchwartzMap.fourier_coe f) ξ

theorem schwartzFourierInv_apply (g : Schwartz d) (x : Euclidean d) :
    (schwartzFourier d).symm g x = integralFourierInv (g : Euclidean d → ℂ) x :=
  congrFun (SchwartzMap.fourierInv_coe g) x

theorem l2Fourier_toLp (f : Schwartz d) :
    l2Fourier d (f.toLp 2 volume) = (schwartzFourier d f).toLp 2 volume :=
  SchwartzMap.toLp_fourier_eq f

theorem l2FourierInv_toLp (g : Schwartz d) :
    (l2Fourier d).symm (g.toLp 2 volume) = ((schwartzFourier d).symm g).toLp 2 volume :=
  SchwartzMap.toLp_fourierInv_eq g

end

end AN06.Fourier
