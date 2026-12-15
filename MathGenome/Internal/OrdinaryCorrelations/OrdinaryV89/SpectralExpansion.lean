import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralExpansion
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositionalMixing
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicPrimes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpExpand
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositionalMixing
open Filter Asymptotics LocalUniformity
open LocalUniformity.SpRecordsSpec LocalUniformity.SpExpandSpec
open scoped Classical

namespace OrdinaryV89.SpectralExpansion

open private bandPrimes_eq gramBand_eq choose_expanding_set eventual_envelope_mul
  exp_envelope_pow square_error_le mixing_of_quadruples from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpExpand

private theorem rho_at_delta0 : WidthSpec.rho0 delta0 = rho0 := by
  norm_num [WidthSpec.rho0, delta0, rho0, min_def]

/-- Apply the finite expansion estimates using the ordinary positional
mixing estimate at the single adopted exponent. -/
theorem expansion_conditional.{a,u,v,w,z}
    (hmix : OrdinaryV89.PositionalMixingSpec.mixingStatement.{w}) :
    SpectralExpansionSpec.expansionStatement.{a,u,v,w,z} := by
  intro D k hD hk
  have hstruct : SpScaleSpec.StructuralParametersAdmissible D k delta0 :=
    ⟨hD, hk, by norm_num [delta0, rho0]⟩
  have hwidth : delta0 ≤ WidthSpec.delta := by
    norm_num [delta0, rho0, WidthSpec.delta]
  obtain ⟨bg, c, C₀, hbg, hA1, _, _, hbudget⟩ :=
    Budget.terminalBudget_conditional.{a} OrdinaryV89.dyadicPrimes D k delta0 hstruct hwidth
  refine ⟨bg, hbg, ?_⟩
  intro ι l X bStar B hX hStar hB H k' d M hd C V E instV instE G hY hh hT Q hQ hJ
  obtain ⟨cₕ, hch, hT⟩ := hT
  obtain ⟨hsc, _, hsub, _⟩ := Budget.logarithmicBudget_conditional l X
    (fun i => (G i).Y) (fun i => (G i).windows.length) hX hY hh
  obtain ⟨hband, hGram⟩ := hbudget l X (fun i => (G i).Y) (fun i => (G i).windows.length)
    (fun i => (G i).T) bStar B cₕ hX hY hh hStar hB hch hT
  have hscale : ∀ᶠ i in l, Real.log (graphScale (G i)) ^ bg ≤ (G i).T ∧
      (G i).T ^ (10 : ℕ) ≤ (G i).windows.length ∧
      Real.log (graphScale (G i)) ^ (1000 : ℝ) ≤ (primeCount (G i).T : ℝ) := by
    filter_upwards [hband] with i hi
    have hcount := (hi.2.2 true false).2.2
    rw [gramBand_eq, ← bandPrimes_eq] at hcount
    exact ⟨hi.1, hi.2.1, hcount⟩
  refine ⟨hscale, hGram, ?_⟩
  change Tendsto (fun i => graphScale (G i)) l atTop at hsc
  have hS := (Real.tendsto_log_atTop.comp hsc).eventually_ge_atTop (1 : ℝ)
  have hN := hsc.eventually_ge_atTop (1 : ℝ)
  have herror := hGram.bound (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨m, hm, hmix⟩ := hmix C.lower C.upper C.discrepancy
    C.lower_pos C.lower_le_upper C.discrepancy_pos.le
  let b₀ i := SpScaleSpec.spectralEnvelope Q (X i)
  have hb₀ (i : ι) : 0 < b₀ i := Real.exp_pos _
  let Cmix i := m * b₀ i
  have hmixSpectral : SpScaleSpec.IsSpectralBound l X Cmix := by
    refine ⟨Q + 1, by linarith, ?_⟩
    filter_upwards [eventual_envelope_mul hX hQ hm] with i hi
    exact (abs_of_pos (mul_pos hm (hb₀ i))).trans_le hi
  have hprime : ∀ᶠ i in l, 1 ≤ (G i).T ∧ 0 < (primeCount (G i).T : ℝ) := by
    filter_upwards [hscale, hS] with i hi hs
    have hbgpos : 0 ≤ bg := (show (0 : ℝ) ≤ 1100 by norm_num).trans
      ((le_max_left (1100 : ℝ) _).trans (le_of_lt hbg))
    exact ⟨(Real.one_le_rpow hs hbgpos).trans hi.1,
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le hi.2.2⟩
  have hmixEv : ∀ᶠ i in l, 0 < Cmix i ∧ mixingEstimate (G i) (Cmix i) := by
    filter_upwards [hJ, hN, hS, hprime, herror] with i hj hn hs ht he
    refine ⟨mul_pos hm (hb₀ i), mixing_of_quadruples (Δ := delta0) (G i) hm hj
      (square_error_le hs (zero_le_one.trans ht.1) hA1 he) ?_⟩
    intro A B'
    have h := hmix Finset.univ A B' (SpRelationSpec.position (G i).windows)
      (graphScale (G i)) (G i).T hn ht.1 (Finset.subset_univ _) (Finset.subset_univ _)
      (fun a _ => (G i).positions a)
      (fun a _ b _ hab => (G i).windows.separated a b hab)
    simpa only [primeCount, bandPrimes_eq, GramSpec.kappa, rho_at_delta0] using h
  refine ⟨Cmix, hmixSpectral, hmixEv, ?_⟩
  intro K d₀ hsize
  let R := max 2 (max m K)
  have hR : 2 ≤ R := le_max_left _ _
  have hmR : m ≤ R := (le_max_left m K).trans (le_max_right _ _)
  have hKR : K ≤ R := (le_max_right m K).trans (le_max_right _ _)
  let b i := SpScaleSpec.spectralEnvelope (Q + 1) (X i)
  have hdom := eventual_envelope_mul hX hQ (show 0 < R by linarith)
  have ht : Tendsto (fun i => SpScaleSpec.tStar (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hX))
  refine ⟨fun i => (b i ^ 12)⁻¹, fun i => (b i ^ 6)⁻¹, ?_, ?_, ?_⟩
  · simpa only [inv_inv] using exp_envelope_pow hX (Q + 1) (by linarith) 12
  · simpa only [inv_inv] using exp_envelope_pow hX (Q + 1) (by linarith) 6
  intro Q₁ hQ₁
  have hcutEnv : SpScaleSpec.IsSpectralBound l X (fun i => SpScaleSpec.spectralEnvelope Q₁ (X i)) :=
    ⟨Q₁, hQ₁, Eventually.of_forall fun _ => (abs_of_pos (Real.exp_pos _)).le⟩
  have hcutSmall := hsub _ hcutEnv 1 zero_lt_one
  filter_upwards [hN, hS, hprime, hmixEv, hsize, hdom, ht.eventually_ge_atTop (1 : ℝ), hcutSmall]
    with i hn hs hp hmi hsz hdom hi hcutSmall
  have hn' := zero_lt_one.trans_le hn
  have hb₀₁ : 1 ≤ b₀ i := Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hR₀ : R ≤ b i := (le_mul_of_one_le_right (by linarith) hb₀₁).trans hdom
  have hb₂ : 2 ≤ b i := hR.trans hR₀
  have hCmix_b : Cmix i ≤ b i := (mul_le_mul_of_nonneg_right hmR (hb₀ i).le).trans hdom
  have hmix_b : mixingEstimate (G i) (b i) := by
    intro A B'
    apply (hmi.2 A B').trans
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmix_b (sq_nonneg _))
    exact add_nonneg (div_nonneg (by positivity) hn'.le)
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hs) _) (Real.sqrt_nonneg _))
  have hb_pos : 0 < b i := (by norm_num : (0 : ℝ) < 2).trans_le hb₂
  refine ⟨by positivity, by positivity, ?_⟩
  intro c₁ hc₁ hcut
  have henvp : 0 < SpScaleSpec.spectralEnvelope Q₁ (X i) := Real.exp_pos _
  have hsmall : Real.log (graphScale (G i)) ^ (-40 : ℝ) ≤ c₁ := by
    have he : SpScaleSpec.spectralEnvelope Q₁ (X i) ≤ Real.log (graphScale (G i)) := by
      simpa only [abs_of_pos henvp, SpScaleSpec.S, Real.rpow_one, graphScale] using hcutSmall
    calc
      _ ≤ Real.log (graphScale (G i)) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
      _ ≤ (SpScaleSpec.spectralEnvelope Q₁ (X i))⁻¹ := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ henvp he
      _ ≤ _ := hc₁
  have hsize' := hsz.2.1.trans (mul_le_mul_of_nonneg_right (hKR.trans hR₀) hn'.le)
  have henv_le : b₀ i ≤ b i :=
    (le_mul_of_one_le_left (hb₀ i).le (show 1 ≤ R by linarith)).trans hdom
  have hdensity := (inv_anti₀ (hb₀ i) henv_le).trans (hsz.2.2.1.trans hsz.2.2.2)
  exact choose_expanding_set (G i) hn' hp.2 hb₂ hsize' hdensity
    hmix_b ((inv_pos.mpr henvp).trans_le hc₁) hsmall hcut

end OrdinaryV89.SpectralExpansion

universe v8_closure_44785ee671bc1879_u0 v8_closure_44785ee671bc1879_u1 v8_closure_44785ee671bc1879_u2 v8_closure_44785ee671bc1879_u3 v8_closure_44785ee671bc1879_u4
theorem _root_.«OrdinaryV89».«SpectralExpansion».«expansion» : _root_.«OrdinaryV89».«SpectralExpansionSpec».«expansionStatement».{v8_closure_44785ee671bc1879_u0, v8_closure_44785ee671bc1879_u1, v8_closure_44785ee671bc1879_u2, v8_closure_44785ee671bc1879_u3, v8_closure_44785ee671bc1879_u4} :=
  @_root_.«OrdinaryV89».«SpectralExpansion».«expansion_conditional».{v8_closure_44785ee671bc1879_u0, v8_closure_44785ee671bc1879_u1, v8_closure_44785ee671bc1879_u2, v8_closure_44785ee671bc1879_u3, v8_closure_44785ee671bc1879_u4} (@_root_.«OrdinaryV89».«PositionalMixing».«positional_mixing».{v8_closure_44785ee671bc1879_u3})
