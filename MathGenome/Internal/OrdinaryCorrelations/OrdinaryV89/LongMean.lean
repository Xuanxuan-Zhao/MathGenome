import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongMean
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongIntegral
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.LongMean

open LocalUniformity Set
open GhalSpec LongConvolutionSpec CommonIntegralSpec
open scoped BigOperators

open private zeta_near_one integral_decaying_power
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongConvolution
open private large_scales
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonIntegral
open private seriesMaximum seriesMaximum_nonneg integral_height_le
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal

/-- At the constant multiplier, the outer integral contributes at most
(1/\log X) to the normalized common-integral bound. -/
private theorem vertical_norm_le {A X y : ℝ} {f : ArithmeticSequence}
    (hA : 0 ≤ A) (hX : 1 < X)
    (hupper :
      ‖multiplierIntegral f X y (fun _ => 1)‖ ≤
        A * (∫ α in (0 : ℝ)..shiftLimit y, ∫ u in (0 : ℝ)..shiftLimit y,
          X ^ (-α) * reciprocalShift X u *
            heightMaximum (truncationHeight X) (fun t =>
              let s := onLine (integrationLine X + u) t
              ‖EulerSpec.dirichletSeries f s * 1 / s‖)))
    (hI : 0 ≤ ∫ u in (0 : ℝ)..shiftLimit y,
      reciprocalShift X u * seriesMaximum f (truncationHeight X) (1 / Real.log X + u)) :
    ‖verticalIntegral f X y X‖ / X ≤
      A * ((1 / Real.log X) * ∫ u in (0 : ℝ)..shiftLimit y,
        reciprocalShift X u * seriesMaximum f (truncationHeight X) (1 / Real.log X + u)) := by
  let η := shiftLimit y
  let g := fun u => reciprocalShift X u *
    seriesMaximum f (truncationHeight X) (1 / Real.log X + u)
  have hnorm : ‖multiplierIntegral f X y (fun _ => 1)‖ = ‖verticalIntegral f X y X‖ / X := by
    have hEq : multiplierIntegral f X y (fun _ => 1) =
        verticalIntegral f X y X / (X : ℂ) := by
      simp only [multiplierIntegral, verticalIntegral, mul_one, div_div]
    rw [hEq, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hfactor :
      (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, X ^ (-α) * g u) =
        (∫ α in (0 : ℝ)..η, X ^ (-α)) * (∫ u in (0 : ℝ)..η, g u) := by
    simp_rw [intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mul_const _ _
  rw [hnorm] at hupper
  simp only [mul_assoc, mul_one, integrationLine, add_assoc] at hupper
  change ‖verticalIntegral f X y X‖ / X ≤
    A * (∫ α in (0 : ℝ)..η, ∫ u in (0 : ℝ)..η, X ^ (-α) * g u) at hupper
  rw [hfactor] at hupper
  exact hupper.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (integral_decaying_power (η := η) hX) hI) hA)

/-- The long-mean estimate (G.5) at the width of the ordinary prime estimates. -/
theorem halaszBound : LongMeanSpec.longMeanStatement := by
  have hΔ : 0 < delta0 := by norm_num [delta0, rho0]
  have hΔ' : delta0 ≤ WidthSpec.delta := by norm_num [delta0, rho0, WidthSpec.delta]
  obtain ⟨A, Xa, hA, _, hUpper⟩ := LongIntegral.sharedUpper
  obtain ⟨R, Xr, hR, _, hCommon⟩ := LocalUniformity.CommonIntegral.common_integral delta0 hΔ hΔ'
  obtain ⟨ε, hε, hζ⟩ := zeta_near_one
  obtain ⟨Xb, hScales⟩ := Filter.eventually_atTop.mp
    (large_scales (Y := 2) hΔ (lt_min (by norm_num : (0 : ℝ) < 1) hε))
  let e := 6 / WidthSpec.rho0 delta0
  have hρ : 0 < WidthSpec.rho0 delta0 := lt_min (by linarith) (by norm_num)
  have he : 0 < e := by dsimp [e]; positivity
  let C := 3 * A + R * e
  refine ⟨C, max 2 (max (max Xa Xr) (max Xb (Real.exp (Real.exp 1)))),
    by dsimp [C]; positivity, le_max_left _ _, ?_⟩
  intro X hX f hf hm hf1
  obtain ⟨hX2, hX⟩ := max_le_iff.mp hX
  obtain ⟨hXar, hXbexp⟩ := max_le_iff.mp hX
  obtain ⟨hXa, hXr⟩ := max_le_iff.mp hXar
  obtain ⟨hXb, hXexp⟩ := max_le_iff.mp hXbexp
  let L := Real.log X
  let d := L⁻¹
  let y := splitPoint delta0 X 1
  let η := shiftLimit y
  let T := truncationHeight X
  have hw : (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  obtain ⟨(hL : 1 ≤ L), hScale⟩ := hScales X hXb
  obtain ⟨_, _, hx, _, _, _, _, hT, _, hd, _, hη, _, hSmall⟩ :=
    hScale 1 X le_rfl hw (Or.inl rfl)
  have hx0 : 0 < X := zero_lt_one.trans hx
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hσ1 : d + η ≤ 1 := hSmall.le.trans (min_le_left _ _)
  have hlogL : 1 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hXexp
    rw [Real.log_exp] at h
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h
  have hlogy : Real.log y = e * Real.log L := by
    change Real.log (max 1 (L ^ e)) = _
    rw [max_eq_right (Real.one_le_rpow hL he.le), Real.log_rpow (by linarith)]
  let J := ∫ σ in d..(1 : ℝ), seriesMaximum f L σ / σ
  let I := ∫ u in (0 : ℝ)..η, (d + u)⁻¹ * seriesMaximum f T (d + u)
  have hIJ : I ≤ J + 2 :=
    integral_height_le hL hη.le hT0 (hSmall.trans_le (min_le_right _ _)) hσ1 hζ f hf
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hη.le (fun u hu =>
    let hdu := add_pos_of_pos_of_nonneg hd hu.1
    mul_nonneg (inv_nonneg.mpr hdu.le) (seriesMaximum_nonneg f hf hT0 hdu))
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith)
    (fun σ hσ =>
      let hσ0 := hd.trans_le hσ.1
      div_nonneg (seriesMaximum_nonneg f hf (by linarith) hσ0) hσ0.le)
  have hVertical : ‖verticalIntegral f X y X‖ / X ≤ A * (d * (J + 2)) := by
    have h := vertical_norm_le hA.le hx
      (hUpper X 1 hXa le_rfl hw f hf hm hf1 (fun _ => 1) continuousOn_const)
      (by simpa only [reciprocalShift, one_div] using hI)
    have hb : ‖verticalIntegral f X y X‖ / X ≤ A * (d * I) := by
      simpa only [reciprocalShift, one_div] using h
    exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIJ hd.le) hA.le)
  have hError := (hCommon X 1 hXr le_rfl hw f hf hm hf1 X (Or.inl rfl)).1
  let S := ∑ n ∈ positiveUpTo X, f n
  let V := verticalIntegral f X y X
  have hSum : ‖S‖ ≤ ‖V‖ + R * (X * Real.log y / L) := by
    calc
      ‖S‖ = ‖V + (S - V)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖V‖ + ‖S - V‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hError _
  have hNormalize : R * (X * Real.log y / L) / X = R * e * (Real.log L / L) := by
    rw [hlogy]
    field_simp [hx0.ne']
  have hAbsorb : d ≤ Real.log L / L := by
    change L⁻¹ ≤ Real.log L / L
    rw [← one_div]
    exact div_le_div_of_nonneg_right hlogL (by linarith)
  dsimp only
  simp only [one_div]
  change ‖S‖ / X ≤ C * (d * J + Real.log L / L)
  calc
    ‖S‖ / X ≤ ‖V‖ / X + R * (X * Real.log y / L) / X := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hSum hx0.le
    _ ≤ A * (d * (J + 2)) + R * e * (Real.log L / L) := by
      rw [hNormalize]
      exact add_le_add_left hVertical _
    _ ≤ _ := by
      have hp : 0 ≤ d * J := mul_nonneg hd.le hJ
      have hq : 0 ≤ Real.log L / L := hd.le.trans hAbsorb
      dsimp only [C]
      nlinarith [mul_le_mul_of_nonneg_left hAbsorb hA.le,
        mul_nonneg hA.le hp, mul_nonneg hA.le hq,
        mul_nonneg (mul_nonneg hR.le he.le) hp]

end OrdinaryV89.LongMean
