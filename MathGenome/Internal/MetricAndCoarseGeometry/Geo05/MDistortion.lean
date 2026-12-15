import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Geo05.MDistortion

/-- The normalized radial sine in curvature `k`. -/
abbrev s : ℝ → ℝ → ℝ := Geo0701.ModelFunctions.s

/-- The radial sine for the curvature-dimension parameters `K` and `N > 1`. -/
def S (K N r : ℝ) : ℝ := s (K / (N - 1)) r

/-- The comparison radius for the curvature-dimension parameters. -/
def D (K N : ℝ) : ℝ≥0∞ := KModels.D (K / (N - 1))

theorem D_eq (K N : ℝ) (hN : 1 < N) :
    D K N = if 0 < K then ENNReal.ofReal (Real.pi * Real.sqrt ((N - 1) / K)) else ⊤ := by
  have hdim : 0 < N - 1 := sub_pos.mpr hN
  unfold D
  change (if 0 < K / (N - 1) then ENNReal.ofReal (Real.pi / Real.sqrt (K / (N - 1)))
    else ⊤) = _
  by_cases hK : 0 < K
  · rw [ite_eq_left (div_pos hK hdim), ite_eq_left hK]
    congr 1
    rw [Real.sqrt_div hK.le, Real.sqrt_div hdim.le]
    have hsK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
    have hsN : Real.sqrt (N - 1) ≠ 0 := (Real.sqrt_pos.mpr hdim).ne'
    field_simp
  · have hcurv : K / (N - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hK) hdim.le
    rw [ite_eq_right (not_lt_of_ge hcurv), ite_eq_right hK]

/-- The distortion coefficient on `r ≥ 0` for `N > 1` and `0 < t < 1`. -/
def tau (K N t r : ℝ) : ℝ≥0∞ :=
  if r = 0 then ENNReal.ofReal t
  else if D K N ≤ ENNReal.ofReal r then ⊤
  else ENNReal.ofReal (t ^ (1 / N) * (S K N (t * r) / S K N r) ^ (1 - 1 / N))

/-- The model radial volume density for nonnegative radii below the cutoff. -/
def w (K N r : ℝ) : ℝ := S K N r ^ (N - 1)

/-- The cumulative model radial volume for nonnegative radii below the cutoff. -/
def V (K N r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, w K N u

end Geo05.MDistortion
