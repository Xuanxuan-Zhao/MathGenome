import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CongruenceExpansion
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LargeValues
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CongruenceExpansion
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LargeValues
open Filter MeasureTheory
open scoped ENNReal Topology

namespace OrdinaryV89.CongruenceExpansion

open CongruenceExpansionSpec (congruenceExpansionStatement)
open LocalUniformity.CongruenceExpansion (totientRatio)
open LocalUniformity.CongruenceExpansionSpec (kernelSize)
open LocalUniformity.GramSpec (largeValueSet)

open private cutoff_exists eventually_two_le primeBand_nonempty kernelSize_pos
  spectral_record_bound positional_mean_bound aggregate_integral density_comparison
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CongruenceExpansion

private theorem eventually_absorb {D : ℝ → ℝ}
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, D N ≤ Real.log N ^ ε)
    {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ N in atTop, M * D N ≤ Real.log N ^ (200 : ℕ) := by
  have hDlog : ∀ᶠ N in atTop, D N ≤ Real.log N := by
    simpa only [Real.rpow_one] using hD 1 zero_lt_one
  filter_upwards [hDlog, Real.tendsto_log_atTop.eventually_ge_atTop (max 1 M)] with N hD hlog
  have hS : 1 ≤ Real.log N := (le_max_left _ _).trans hlog
  calc
    M * D N ≤ M * Real.log N := mul_le_mul_of_nonneg_left hD hM
    _ ≤ Real.log N ^ (2 : ℕ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlog) (by linarith)
    _ ≤ Real.log N ^ (200 : ℕ) := pow_le_pow_right₀ hS (by decide)

/-- Congruence expansion at the adopted width follows from the aggregate
large-value estimate at threshold exponent 100. -/
theorem congruence_expansion_conditional
    (largeValueMeasure : LargeValuesSpec.largeValueMeasureStatement) :
    congruenceExpansionStatement := by
  classical
  intro A₁ B L U C₀ hA₁ _hB hL hLU hC₀ m hm
  let B' := max B 1
  obtain ⟨Φ, hΦ⟩ := cutoff_exists
  obtain ⟨Cgram, hCgram, measureBound⟩ :=
    largeValueMeasure Φ hΦ A₁ 100 B' hA₁ (by norm_num) hA₁
      (zero_le_one.trans (le_max_right _ _))
  obtain ⟨Cgeom, hCgeom, recordBound⟩ := spectral_record_bound L C₀ hL hC₀
  obtain ⟨Cmean, hCmean, meanBound⟩ := positional_mean_bound L U hL hLU
  obtain ⟨c, hc, ratioBound⟩ := totientRatio m hm
  refine ⟨2 * Cgeom * Cgram / c, by positivity, ?_⟩
  intro T D n k x a hdata hD hkappa
  have hT := eventually_two_le (Δ := delta0) (by norm_num [delta0, rho0]) hA₁
    (hdata.mono fun _ hd => hd.1) hkappa
  have hparams : ∀ᶠ N : ℝ in atTop,
      2 ≤ T N ∧ 0 ≤ N ∧ 0 < n N ∧ (n N : ℝ) ≤ N ^ B' ∧ N ≤ N ^ B' := by
    filter_upwards [hdata, hT, eventually_ge_atTop (1 : ℝ)] with N hd hscale hN
    refine ⟨hscale, zero_le_one.trans hN, hd.2.2.1, hd.2.2.2.1.trans ?_, ?_⟩
    · exact Real.rpow_le_rpow_of_exponent_le hN (le_max_left _ _)
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN (le_max_right B (1 : ℝ))
  have hlarge := measureBound T (fun N => N) n hparams hkappa
  have habsorb := eventually_absorb hD (M := 2 * Cgeom * Cmean) (by positivity)
  filter_upwards [hdata, hT, hlarge, habsorb, eventually_ge_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hd hscale hlarge hsmall hN hS
  rcases hd with ⟨hTpos, hDN, hn, _, hk, hx, hxsep⟩
  have : NeZero (n N) := ⟨hn.ne'⟩
  let := Fintype.ofFinite (DirichletCharacter ℂ (n N))
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hSpos : 0 < Real.log N := zero_lt_one.trans_le hS
  intro l r hlow
  have hp : 0 < ((primeBand (T N) l r).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (primeBand_nonempty hscale l r)
  have hexceptional : (∑ χ : DirichletCharacter ℂ (n N),
      volume (largeValueSet (T N) N (Real.log N) 100 l r (fun _ => 1) χ)) ≤
      ENNReal.ofReal (Cgram * Real.log N ^ (200 : ℕ)) := by
    have hmeasure := hlarge l r (fun _ => 1) (fun _ _ => by simp)
    rw [tsum_fintype] at hmeasure
    norm_num at hmeasure
    exact hmeasure
  have hIntegral := aggregate_integral m (T N) N (Real.log N) Cmean Cgram l r
    (x N) (a N) hNpos.le hSpos hCgram (meanBound (x N) (a N) N hN hx hxsep) hexceptional
  have hRecord := recordBound m hm (x N) (a N) (T N) N l r hTpos hNpos (fun i => (hx i).1)
  exact density_comparison hp (by exact_mod_cast hk) hNpos
    (by exact_mod_cast Nat.totient_pos.mpr hn) (by exact_mod_cast kernelSize_pos m (n N))
    hSpos (zero_lt_one.trans_le hDN) hc hsmall (ratioBound (n N) hn) hlow
    (hRecord.trans (mul_le_mul_of_nonneg_left hIntegral (by positivity)))

end OrdinaryV89.CongruenceExpansion

theorem _root_.«OrdinaryV89».«CongruenceExpansion».«congruence_expansion» : _root_.«OrdinaryV89».«CongruenceExpansionSpec».«congruenceExpansionStatement» :=
  @_root_.«OrdinaryV89».«CongruenceExpansion».«congruence_expansion_conditional» (@_root_.«OrdinaryV89».«LargeValues».«large_value_measure»)
