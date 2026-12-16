import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LargeValues
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LargeValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology
open OrdinaryV89 (delta0 rho0 gramCutoff)
open LocalUniformity.GramSpec (kappa primeBand bandSum largeValueSet)

namespace ShiftLimits.Analytic

open LargeValuesSpec (GramSmall)

private theorem rho0_pos : 0 < rho0 := by norm_num [rho0]

private theorem width_rho_eq : LocalUniformity.WidthSpec.rho0 delta0 = rho0 :=
  OrdinaryV89.width_rho

private theorem gramSmall_iff {A₁ : ℝ} {T : ℝ → ℝ} :
    GramSmall A₁ T ↔
      Tendsto (fun N => kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) := by
  simp only [GramSmall, kappa, width_rho_eq]

private theorem scale_tendsto_atTop {A₁ : ℝ} (hA₁ : 100 ≤ A₁) {T : ℝ → ℝ}
    (hT : ∀ᶠ N in atTop, 0 < T N) (hsmall : GramSmall A₁ T) :
    Tendsto T atTop atTop := by
  refine tendsto_atTop.mpr fun X => ?_
  have hthreshold : 0 < (max 1 X) ^ (-rho0) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 X)) _
  have hlim := (gramSmall_iff.mp hsmall).eventually_lt_const hthreshold
  filter_upwards [hT, Real.tendsto_log_atTop.eventually_ge_atTop 1, hlim]
    with N hTN hS hlim
  by_contra! h
  have hdec := Real.rpow_le_rpow_of_nonpos hTN (h.le.trans (le_max_right 1 X))
    (neg_nonpos.mpr rho0_pos.le)
  have hκ : (T N) ^ (-rho0) ≤ kappa delta0 N (T N) := by
    rw [kappa, width_rho_eq]
    exact (le_mul_of_one_le_left (by positivity) hS).trans
      (le_add_of_nonneg_right (by positivity))
  have hκnonneg : 0 ≤ kappa delta0 N (T N) :=
    (Real.rpow_nonneg hTN.le _).trans hκ
  have hpow : 1 ≤ Real.log N ^ (2 * A₁) := Real.one_le_rpow hS (by linarith)
  exact (not_lt_of_ge (hdec.trans (hκ.trans
    (le_mul_of_one_le_right hκnonneg hpow)))) hlim

open private band_continuous from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LargeValues

private theorem bounds_at_smaller_exponent {q : ℕ} {T V S A₁ a C : ℝ}
    {l r : Bool} {c : ℕ → ℂ} (hS : 1 ≤ S) (ha : a ≤ A₁)
    (hn : 0 < ((primeBand T l r).card : ℝ))
    (hmass : (∑' χ : DirichletCharacter ℂ q,
      ∫⁻ t in largeValueSet T V S A₁ l r c χ, ENNReal.ofReal (‖bandSum T l r c χ t‖ ^ 2)) ≤
      ENNReal.ofReal (C * ((primeBand T l r).card : ℝ) ^ 2)) :
    (∑' χ : DirichletCharacter ℂ q,
      ∫⁻ t in largeValueSet T V S a l r c χ, ENNReal.ofReal (‖bandSum T l r c χ t‖ ^ 2)) ≤
      ENNReal.ofReal (C * ((primeBand T l r).card : ℝ) ^ 2) ∧
    (∑' χ : DirichletCharacter ℂ q, volume (largeValueSet T V S a l r c χ)) ≤
      ENNReal.ofReal (C * S ^ (2 * a)) := by
  let n : ℝ := (primeBand T l r).card
  let H := (n * S ^ (-a)) ^ 2
  let L (χ : DirichletCharacter ℂ q) := largeValueSet T V S a l r c χ
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hH : 0 < H := by dsimp [H, n]; positivity
  have hsub (χ : DirichletCharacter ℂ q) : L χ ⊆ largeValueSet T V S A₁ l r c χ := by
    intro t ht
    exact ⟨ht.1, (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hS (neg_le_neg ha)) hn.le).trans ht.2⟩
  have hmass' : (∑' χ : DirichletCharacter ℂ q,
      ∫⁻ t in L χ, ENNReal.ofReal (‖bandSum T l r c χ t‖ ^ 2)) ≤
      ENNReal.ofReal (C * n ^ 2) :=
    (ENNReal.tsum_le_tsum fun χ => lintegral_mono_set (hsub χ)).trans hmass
  refine ⟨hmass', ?_⟩
  have hL (χ : DirichletCharacter ℂ q) : MeasurableSet (L χ) :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isClosed_le continuous_const (band_continuous χ).norm).measurableSet
  have hmul : ENNReal.ofReal H * (∑' χ : DirichletCharacter ℂ q, volume (L χ)) ≤
      ENNReal.ofReal (C * n ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun χ => ?_).trans hmass'
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hL χ) (fun t ht =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg hn.le (Real.rpow_nonneg hSpos.le _)) ht.2 2))
  have hcancel : (S ^ (-a)) ^ 2 * S ^ (2 * a) = 1 := by
    rw [pow_two, ← Real.rpow_add hSpos, ← Real.rpow_add hSpos,
      show -a + -a + 2 * a = 0 by ring, Real.rpow_zero]
  have hprod : H * (C * S ^ (2 * a)) = C * n ^ 2 := by
    dsimp only [H]
    rw [mul_pow, show n ^ 2 * (S ^ (-a)) ^ 2 * (C * S ^ (2 * a)) =
      C * n ^ 2 * ((S ^ (-a)) ^ 2 * S ^ (2 * a)) by ring, hcancel, mul_one]
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hH).ne' ENNReal.ofReal_ne_top).mp
  rwa [← ENNReal.ofReal_mul hH.le, hprod]

/-- The translated-mesh estimate at the top exponent supplies the mass bound
simultaneously at every smaller exponent. Dividing by the squared threshold
gives the measure bound at the actual exponent. -/
theorem large_values : LargeValuesSpec.largeValuesStatement := by
  intro A₁ B hA₁ hB
  have hApos : 0 < A₁ := by linarith
  obtain ⟨C, hC, hbound⟩ := OrdinaryV89.LargeValues.large_values
    gramCutoff OrdinaryV89.gramCutoff_valid A₁ A₁ B hA₁ hApos le_rfl hB
  obtain ⟨d, _, X, hd, _, hX, hcounts⟩ := OrdinaryV89.PrimeCounts.dyadicPrimesAllEndpoints
  refine ⟨C, hC, fun T V q hparam hsmall => ?_⟩
  have hT := scale_tendsto_atTop hA₁ (hparam.mono fun _ h => h.1) hsmall
  have hparams : ∀ᶠ N in atTop, 2 ≤ T N ∧ 0 ≤ V N ∧ 0 < q N ∧
      (q N : ℝ) ≤ N ^ B ∧ V N ≤ N ^ B := by
    filter_upwards [hT.eventually_ge_atTop 2, hparam] with N hTN hN using ⟨hTN, hN.2⟩
  filter_upwards [hbound T V q hparams (gramSmall_iff.mp hsmall),
    hT.eventually_ge_atTop X, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hmass hTN hS
  intro a _ ha l r c hc
  have hTtwo : 2 ≤ T N := by linarith
  have hlog : 0 < Real.log (T N) := Real.log_pos (by linarith)
  have hn := (mul_pos hd (div_pos (by linarith : 0 < T N) hlog)).trans_le
    (hcounts (T N) hTN l r).1
  exact bounds_at_smaller_exponent hS ha hn (hmass l r c hc).1

private theorem log_error_bound {T : ℝ} (hT : 1 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2 ≤
      (64 * (2 : ℝ) ^ (1 / 4 : ℝ)) * T ^ (-rho0) := by
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have h2T : 0 ≤ 2 * T := by positivity
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hlogle := Real.log_le_rpow_div h2T (by norm_num : (0 : ℝ) < 1 / 8)
  have hsq := pow_le_pow_left₀ hlog hlogle 2
  calc
    _ ≤ T ^ (-(1 / 2 : ℝ)) * (((2 * T) ^ (1 / 8 : ℝ)) / (1 / 8)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (64 * (2 : ℝ) ^ (1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) := by
      rw [div_pow, ← Real.rpow_mul_natCast h2T,
        show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hTpos.le]
      calc
        _ = (64 * (2 : ℝ) ^ (1 / 4 : ℝ)) * (T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hTpos, show -(1 / 2 : ℝ) + 1 / 4 = -(1 / 4) by norm_num]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [rho0])) (by positivity)

/-- A scale of at least `(log N)^b` with the stipulated exponent makes the
Gram error little-o of the square of the smallest threshold. -/
theorem sufficient_scale : LargeValuesSpec.sufficientScaleStatement := by
  intro A₁ b hA₁ hb T hscale
  have hbpos : 0 < b := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hb)
  have hbrho : 2 * A₁ + 3 < b * rho0 :=
    (div_lt_iff₀ rho0_pos).mp ((le_max_right _ _).trans_lt hb)
  let K := 64 * (2 : ℝ) ^ (1 / 4 : ℝ)
  let e := b * rho0 - (1 + 2 * A₁)
  have he : 0 < e := by dsimp [e]; linarith
  have hlim : Tendsto (fun N : ℝ => (1 + K) * Real.log N ^ (-e)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop he).comp Real.tendsto_log_atTop)
  unfold GramSmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hscale, Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hscale hS
    have hT : 0 ≤ T N := (Real.rpow_nonneg (zero_le_one.trans hS) b).trans hscale
    have hSnonneg : 0 ≤ Real.log N := zero_le_one.trans hS
    positivity
  · filter_upwards [hscale, Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hscale hS
    let S := Real.log N
    have hSpos : 0 < S := zero_lt_one.trans_le hS
    have hT : 1 ≤ T N := (Real.one_le_rpow hS hbpos.le).trans hscale
    have hdec : (T N) ^ (-rho0) ≤ S ^ (b * (-rho0)) := by
      rw [Real.rpow_mul hSpos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hscale (neg_nonpos.mpr rho0_pos.le)
    change (S * (T N) ^ (-rho0) +
      (T N) ^ (-(1 / 2 : ℝ)) * Real.log (2 * T N) ^ 2) * S ^ (2 * A₁) ≤ _
    calc
      _ ≤ (S * (T N) ^ (-rho0) + K * (T N) ^ (-rho0)) * S ^ (2 * A₁) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (log_error_bound hT)) (by positivity)
      _ ≤ ((1 + K) * S) * S ^ (b * (-rho0)) * S ^ (2 * A₁) := by
        rw [← add_mul]
        gcongr
        have hK : 0 ≤ K := by dsimp [K]; positivity
        nlinarith [mul_nonneg hK (sub_nonneg.mpr hS)]
      _ = (1 + K) * S ^ (-e) := by
        have hpow : S * S ^ (b * (-rho0)) * S ^ (2 * A₁) = S ^ (-e) := calc
          _ = S ^ (1 : ℝ) * S ^ (b * (-rho0)) * S ^ (2 * A₁) := by rw [Real.rpow_one]
          _ = _ := by
            rw [← Real.rpow_add hSpos, ← Real.rpow_add hSpos]
            congr 1
            dsimp [e]
            ring
        rw [mul_assoc (1 + K), mul_assoc (1 + K), hpow]

end ShiftLimits.Analytic
