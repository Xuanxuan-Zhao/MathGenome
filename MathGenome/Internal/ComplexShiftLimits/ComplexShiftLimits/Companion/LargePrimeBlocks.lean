import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LargePrimeBlocks
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TwoScaleData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.LargePrimeBlocks

open Filter
open TwoScaleData (fullCorrelation blockMoment)

open private fullCorrelation_bounded from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
open private power_mean blockMoment_bounds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks

theorem largePrimeBlocks : LargePrimeBlocksSpec.largePrimeBlocksStatement := by
  intro k hk h d₀ hInj hZero
  obtain ⟨C, P₀, hC, hestimate⟩ :=
    OrdinaryV89.AffineLargeBlocks.largeBlocks hk h d₀ hInj hZero
  refine ⟨C, P₀, hC, ?_⟩
  intro v A d hd hp
  have hbound := @(hestimate A d hd hp).1
  refine ⟨hbound, ?_⟩
  intro B Aux _ P J ν D γ hγ hP hlow
  have hkpos : 0 < k := by omega
  let L (n : ℕ) : ℝ := ‖fullCorrelation d (D n)‖
  let r : ℕ := 2 ^ k
  let F (t : ℝ) : ℝ := (max 0 t / C) ^ r
  have hF : Monotone F := fun a b hab =>
    pow_le_pow_left₀ (div_nonneg (le_max_left _ _) hC.le)
      (div_le_div_of_nonneg_right (max_le_max_left _ hab) hC.le) _
  have hcont : Continuous F := by unfold F; fun_prop
  have hL_nonneg (n : ℕ) : 0 ≤ L n := norm_nonneg _
  have hL_le_one (n : ℕ) : L n ≤ 1 := fullCorrelation_bounded (D n)
  have hL_below : IsBoundedUnder (· ≥ ·) atTop L :=
    isBoundedUnder_of ⟨0, hL_nonneg⟩
  have hL_cobounded : IsCoboundedUnder (· ≥ ·) atTop L :=
    isCoboundedUnder_ge_of_le (x := 1) atTop hL_le_one
  have hγpos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  refine ⟨by positivity, ?_⟩
  calc
    (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) = F (‖γ‖ / 2) := by
      dsimp only [F, r]
      rw [max_eq_right (by positivity : 0 ≤ ‖γ‖ / 2), div_div]
    _ ≤ F (liminf L atTop) := hF hlow
    _ = liminf (F ∘ L) atTop :=
      hF.map_liminf_of_continuousAt L hcont.continuousAt hL_cobounded hL_below
    _ ≤ liminf (fun n => blockMoment (D n) hkpos r) atTop := by
      apply liminf_le_liminf
      · filter_upwards [tendsto_atTop.mp hP P₀] with n hn
        have hb : L n / C ≤ blockMoment (D n) hkpos 1 :=
          (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hbound (D n) hn)
        change F (L n) ≤ _
        dsimp only [F]
        rw [max_eq_right (hL_nonneg n)]
        exact (pow_le_pow_left₀ (div_nonneg (hL_nonneg n) hC.le) hb r).trans
          (power_mean (D n) hkpos r)
      · exact isBoundedUnder_of ⟨0, fun n => by dsimp [F]; positivity⟩
      · exact isCoboundedUnder_ge_of_le (x := 1) atTop
          (fun n => (blockMoment_bounds (D n) hkpos r).2)

end ComplexShiftLimits.Companion.LargePrimeBlocks
