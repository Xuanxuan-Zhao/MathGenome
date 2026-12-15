import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralCells
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicPrimes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpDivide
import Batteries.Tactic.OpenPrivate

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.SpectralCells

noncomputable section

universe w u v

open LocalUniformity (ArithmeticSequence IntegerSequence)
open LocalUniformity.SpDivide (excessMass)
open LocalUniformity.SpDivideSpec
open LocalUniformity.SpecdefSpec (IsTerminalScale IsTerminalWeightData characteristicLayer
  logPrimeBand intermediateWeight filtrationStretch intervalWeight IsTerminalAtom)
open LocalUniformity.GridDSpec (UnitGridObstruction)
open LocalUniformity.SpScaleSpec (L N tStar spectralEnvelope)

open private tendsto_L tendsto_tStar eventual_separated_at_all_primes
  divided_atom maskedTest_mono intermediateWeight_nonnegative mem_fullBin mem_logPrimeBand
  eventually_envelope_le_logPower eventual_band_mass_bounds full_bin_harmonic_bound
  eventual_full_bin_card biased_bin cell_output eventually_envelope_dominates
  eventually_Y_ge_constant_logPower eventually_grid_and_bad
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpDivide

open private masked_one_bounded
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSeparated

set_option maxHeartbeats 800000 in
/-- The divided-cell comparison using the elementary dyadic prime count. -/
theorem comparison : SpectralCellsSpec.comparisonStatement.{w,u,v} := by
  classical
  intro ι l X P Y h ν ρ α a b B s D k d second lo hi hLo F hscale hw hρ hlo hhi hhLo hF hd hdD
  have hwfull := hw
  obtain ⟨_, _, hb, hbB, _, hsecond, hpData, _⟩ := hw
  have hb0 : 0 < b := by linarith
  have hB0 : 0 < B := by linarith
  let H := hi + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 := zero_lt_one.trans_le hH
  obtain ⟨c, _, hc, _, hBandM⟩ := eventual_band_mass_bounds SpWeight.harmonicMass hscale.1 b B hb0 hbB
  obtain ⟨_, K, _, hK, hExpandedM⟩ := eventual_band_mass_bounds SpWeight.harmonicMass hscale.1 (b / 2) (B + 1)
    (by linarith) (by linarith)
  obtain ⟨kLen, _, hLength⟩ := hscale.2.2
  obtain ⟨C₁, hC₁, hExcess⟩ := excessMass l X P Y h ν a b B s second lo hi hLo
    hscale hwfull hlo hhi hhLo (F + 1) (by positivity)
  have hSep := eventual_separated_at_all_primes SpSeparated.separated.{w,u,v} l X P Y ν a b B s second H
    hscale.1 hscale.2.1 hwfull hH0 D k 1 2 (F + 1) 1 (kLen + 1) (F + 2)
      (by norm_num) (by positivity) one_pos (by linarith) (by positivity)
  -- Fix the retention exponent before setting the divided obstruction threshold.
  refine ⟨F + 2, by positivity, ?_⟩
  intro E hE
  let ε := min (1 / 8 : ℝ) (b / 24)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  let M₁ := max (16 * K / c) 8
  have hM₁ : 0 < M₁ := (by norm_num : (0 : ℝ) < 8).trans_le (le_max_right _ _)
  have hlogGrow (a' : ℝ) (ha' : 0 < a') := (tendsto_rpow_atTop ha').comp (tendsto_L hscale.1)
  filter_upwards [
    hρ, hpData, hBandM, hExpandedM, hLength, hExcess, hSep,
    eventual_full_bin_card OrdinaryV89.dyadicPrimes hscale.1 b hb0,
    eventually_grid_and_bad hscale.1 b B F E c hc hb hbB (d * filtrationStretch D k d) d,
    eventually_envelope_dominates hscale.1 hF.le (show F < F + 1 by linarith) hM₁ 2,
    eventually_envelope_dominates hscale.1 hF.le (show F < F + 1 by linarith) (show 0 < 4 * C₁ by positivity) 2,
    eventually_envelope_dominates hscale.1 (show 0 ≤ F + 1 by linarith)
      (show F + 1 < F + 2 by linarith) (show 0 < 96 * H by positivity) 3,
    eventually_envelope_dominates hscale.1 (show 0 ≤ F + 1 by linarith)
      (show F + 1 < F + 2 by linarith) (show 0 < 144 + 4 * H by positivity) 2,
    eventually_envelope_le_logPower hscale.1 (F + 1) ε hε,
    eventually_Y_ge_constant_logPower hscale.1 hscale.2.1 (max (4 / lo) 1) (kLen + 1 + B),
    (tendsto_tStar hscale.1).eventually_ge_atTop 1,
    (tendsto_L hscale.1).eventually_ge_atTop (max 2 hLo⁻¹),
    (hlogGrow (b / 2) (by linarith)).eventually_ge_atTop 4,
    (hlogGrow (b - 1 / 10) (by linarith)).eventually_ge_atTop 2,
    (hlogGrow (b / 8) (by linarith)).eventually_ge_atTop (576 * H),
    (hlogGrow (1 / 2) (by norm_num)).eventually_ge_atTop 48
  ] with i hiρ hiP hiM hiM' hiLen hiExc hiSep hiCard hiGrid hdom hExcDom hSepDom hOutDom
    hQLog hYbig ht hLi hBinLo hPLo hVarpiConst hEllConst
  intro h' hh₁ hh₂ G M basis m V hLayers hV hNo
  let L₀ := L (X i)
  let Q := spectralEnvelope F (X i)
  let q := spectralEnvelope (F + 1) (X i)
  let U := spectralEnvelope E (X i)
  let Qout := spectralEnvelope (F + 2) (X i)
  let R := logPrimeBand (X i) b B
  let W := intermediateWeight (X i) (P i) (ν i) s second
  let I (j : Fin m) := (V j).window
  have hL₂ : 2 ≤ L₀ := (le_max_left _ _).trans hLi
  have hL1 : 1 ≤ L₀ := by linarith
  have hL0 : 0 < L₀ := by linarith
  have hQ : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hq : 1 ≤ q := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hU : 1 ≤ U := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hQ0 := zero_lt_one.trans_le hQ
  have hq0 := zero_lt_one.trans_le hq
  have hQout0 : 0 < Qout := Real.exp_pos _
  have hfor j := hV.2.2.2.2.2 j
  have hlist : ∀ j, lo * Y i ≤ (I j).v ∧ (I j).v ≤ hi * Y i ∧ (I j).length = h' :=
    fun j => ⟨(hfor j).1, (hfor j).2.1, (hfor j).2.2.1⟩
  have hdisj := hV.2.2.2.2.1
  have hh : 0 < h' := hV.1
  have hY : 0 < Y i := hV.2.1
  have hhBounds : L₀ ^ (10 * B + 1) ≤ h' ∧ h' ≤ L₀ ^ (kLen + 1) := by
    have hinv : hLo⁻¹ ≤ L₀ := (le_max_right _ _).trans hLi
    have hLoL : L₀⁻¹ ≤ hLo := inv_le_of_inv_le₀ hhLo hinv
    constructor
    · calc
        _ = L₀⁻¹ * L₀ ^ (10 * B + 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; congr 1; ring
        _ ≤ hLo * h i := mul_le_mul hLoL hiLen.1 (Real.rpow_nonneg hL0.le _) hhLo.le
        _ ≤ _ := hh₁
    · refine hh₂.trans ?_
      rw [div_eq_mul_inv, Real.rpow_add hL0, Real.rpow_one]
      exact mul_le_mul hiLen.2 hinv (inv_nonneg.mpr hhLo.le) (Real.rpow_nonneg hL0.le _)
  have hPdisj : 2 * P i ≤ L₀ ^ b := by
    calc
      _ ≤ 2 * L₀ ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hiP.2.1 (by norm_num)
      _ ≤ L₀ ^ (b - 1 / 10) * L₀ ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hPLo (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hνnonneg := hiP.2.2.1
  have hats j p (hp : p ∈ R) :
      IsTerminalAtom.{u,v} D k d Q ((I j).divide (p : ℝ)) (dilateTest p (V j).test) := by
    obtain ⟨_, _, hjLen, hg, hLip, hLipQ, hObs, hSmooth, hPeriod, _⟩ := hfor j
    exact divided_atom basis (V j) Q p (mem_logPrimeBand.mp hp).1.pos
      (hjLen.symm ▸ hh) hd.ne' hdD hLayers hV.2.2.2.1 hg hLip hLipQ hObs hSmooth hPeriod
  have hanorm j p (hp : p ∈ R) n (hn : n ∈ ((I j).divide (p : ℝ)).integers) :
      ‖dilateTest p (V j).test n‖ ≤ 1 := by
    obtain ⟨A', hA, heq⟩ := SpSeparated.restriction.{u,v} D k d Q 1 ((I j).divide p) _ one_pos (hats j p hp)
    rw [← heq n hn]
    exact masked_one_bounded hA n
  have hExcess' : (∑ p ∈ R, harmonicLaw R p * ∑ j : Fin m,
      let w := meanWeight ((I j).divide (p : ℝ)) W
      if 2 < w then w else 0) ≤ Q⁻¹ * (N (Y i) h' / Q) / 4 := by
    have h := hiExc h' hh₁ hh₂ m I hdisj hlist
    change _ / N (Y i) h' ≤ C₁ * Real.exp (-(tStar (X i) ^ (F + 1))) at h
    have hUnnorm := (div_le_iff₀ (show 0 < N (Y i) h' from div_pos hY hh)).mp h
    have h₁ : C₁ * Real.exp (-(tStar (X i) ^ (F + 1))) ≤ Q⁻¹ * Q⁻¹ / 4 := by
      have h₂ : Real.exp (-(tStar (X i) ^ (F + 1))) = q⁻¹ := Real.exp_neg _
      rw [h₂, ← div_eq_mul_inv]
      have h₃ : C₁ / q ≤ 1 / (4 * Q ^ 2) := by
        rw [div_le_div_iff₀ hq0 (by positivity)]
        simpa only [one_mul, mul_comm, mul_left_comm, mul_assoc] using hExcDom
      exact h₃.trans_eq (by field_simp)
    exact hUnnorm.trans ((mul_le_mul_of_nonneg_right h₁ (div_nonneg hY.le hh.le : 0 ≤ N (Y i) h')).trans_eq (by unfold N; ring))
  -- Use the exact division identity and discard excess mass and bad primes.
  have hMassFull := (full_bin_harmonic_bound hL₂ hb0 hbB hBinLo).trans hiM'.2
  obtain ⟨j, hBinMin, hBinMax, success, hSuccess, hSuccessProp⟩ :=
    biased_bin basis V (X i) (Y i) h' b B U (P i) (ν i) s second (ρ i) (α i)
      Q lo hi c K hQ hc hK hL1 hb hbB hPdisj hsecond hiρ.1 hiρ.2 hνnonneg hV hanorm hU
      (hiGrid.1.trans hhBounds.1) hNo hiM.1 hMassFull hiGrid.2 hExcess'
  let T : ℝ := (2 : ℝ) ^ j
  let ell := h' / T
  have hT : 0 < T := by positivity
  have hT₁ : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hell : 0 < ell := div_pos hh hT
  have hEllLo : L₀ ≤ ell := by
    rw [le_div_iff₀ hT]
    calc
      _ ≤ L₀ * L₀ ^ B := mul_le_mul_of_nonneg_left hBinMax hL0.le
      _ ≤ L₀ ^ (10 * B + 1) := by
        nth_rw 1 [← Real.rpow_one L₀]
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ _ := hhBounds.1
  have hEllHi : ell ≤ L₀ ^ (kLen + 1) := (div_le_self hh.le hT₁).trans hhBounds.2
  have hLarge : 4 * T * h' ≤ lo * Y i := by
    have hlower : 4 / lo * L₀ ^ (kLen + 1 + B) ≤ Y i :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)).trans hYbig
    calc
      _ ≤ 4 * L₀ ^ B * L₀ ^ (kLen + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBinMax (by norm_num)) hhBounds.2 hh.le (by positivity)
      _ = lo * ((4 / lo) * L₀ ^ (kLen + 1 + B)) := by
        rw [show L₀ ^ (kLen + 1 + B) = L₀ ^ (kLen + 1) * L₀ ^ B from Real.rpow_add hL0 _ _]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hlo.le
  have hN : 1 ≤ N (Y i) h' := by
    have hne : h' ≤ Y i := by
      calc
        _ ≤ L₀ ^ (kLen + 1) := hhBounds.2
        _ ≤ L₀ ^ (kLen + 1 + B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ ≤ _ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (le_max_right (4 / lo) 1) (Real.rpow_nonneg hL0.le _)).trans hYbig
    exact (one_le_div hh).mpr hne
  have hdomQ : 8 * Q ≤ q := by
    change M₁ * Q ^ 2 ≤ q at hdom
    have h₁ : 8 ≤ M₁ := le_max_right _ _
    nlinarith only [hdom, mul_le_mul_of_nonneg_right h₁ (sq_nonneg Q),
      mul_nonneg hQ0.le (sub_nonneg.mpr hQ)]
  have hOut : 144 * q ^ 2 + 4 * H * q ≤ Qout := by
    change (144 + 4 * H) * q ^ 2 ≤ Qout at hOutDom
    have h₁ : q ≤ q ^ 2 := le_self_pow₀ hq (by norm_num)
    nlinarith only [hOutDom, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * H by positivity)]
  have hQbin : (16 * K / c) * Q ^ 2 ≤ q :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg Q)).trans hdom
  have hQp (n : ℕ) : q ^ n ≤ L₀ ^ (ε * n) :=
    (pow_le_pow_left₀ hq0.le hQLog n).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le])
  have hellSize : 48 * q ^ 2 ≤ ell := by
    have hbound : q ^ 2 ≤ L₀ ^ (1 / 2 : ℝ) :=
      (hQp 2).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h := min_le_left (1 / 8 : ℝ) (b / 24)
        change ε ≤ 1 / 8 at h
        norm_num; linarith only [h]))
    calc
      _ ≤ L₀ ^ (1 / 2 : ℝ) * L₀ ^ (1 / 2 : ℝ) :=
        mul_le_mul hEllConst hbound (sq_nonneg _) (Real.rpow_nonneg hL0.le _)
      _ = L₀ := by rw [← Real.rpow_add hL0]; norm_num
      _ ≤ ell := hEllLo
  have hvarpi : 144 * q ^ 2 ≤ (fullBin T).card / (4 * H * q) := by
    rw [le_div_iff₀ (by positivity)]
    have hbound : q ^ 3 ≤ L₀ ^ (b / 8) :=
      (hQp 3).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h := min_le_right (1 / 8 : ℝ) (b / 24)
        change ε ≤ b / 24 at h
        norm_num; linarith only [h]))
    calc
      _ = (576 * H) * q ^ 3 := by ring
      _ ≤ L₀ ^ (b / 8) * L₀ ^ (b / 8) :=
        mul_le_mul hVarpiConst hbound (by positivity) (Real.rpow_nonneg hL0.le _)
      _ = L₀ ^ (b / 4) := by rw [← Real.rpow_add hL0]; congr 1; ring
      _ ≤ _ := hiCard j hBinMin
  let J (e : Fin m × ℕ) := (I e.1).divide (e.2 : ℝ)
  let A (e : Fin m × ℕ) := dilateTest e.2 (V e.1).test
  have hmasked e (he : e ∈ success) :
      ∃ A', SpSeparatedSpec.IsMaskedTest.{u,v} D k q ell A' ∧ ∀ n ∈ (J e).integers, A' n = A e n := by
    obtain ⟨hR, hbin, _, _, _⟩ := hSuccessProp e he
    obtain ⟨A', hA', heq⟩ := SpSeparated.restriction.{u,v} D k d Q ell (J e) (A e) hell (hats e.1 e.2 hR)
    have hp := (mem_fullBin.mp hbin).2
    have hJlen : ell / 2 ≤ (J e).length := by
      change ell / 2 ≤ (I e.1).length / (e.2 : ℝ)
      rw [(hlist e.1).2.2, show ell / 2 = h' / (2 * T) by unfold ell; ring]
      exact div_le_div_of_nonneg_left hh.le (hT.trans_le hp.1) hp.2.le
    have hJ0 : 0 < (J e).length := (by positivity : 0 < ell / 2).trans_le hJlen
    refine ⟨A', maskedTest_mono hA' (max_le ?_ ?_), heq⟩
    · linarith only [hQ, hdomQ]
    · rw [div_le_iff₀ hJ0]
      calc
        Q * ell = (2 * Q) * (ell / 2) := by ring
        _ ≤ q * (ell / 2) := mul_le_mul_of_nonneg_right
          (by linarith only [hQ, hdomQ]) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hJlen hq0.le
  have hw₀ := intermediateWeight_nonnegative (X i) (P i) (ν i) s second hνnonneg
  have hCount : N (Y i) h' * ((fullBin T).card : ℝ) / q ≤ (success.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hQbin).trans hSuccess
  have hqOut : q ≤ Qout := by
    have h := le_self_pow₀ hq (show (2 : ℕ) ≠ 0 by norm_num)
    have hHq : 0 ≤ 4 * H * q := by positivity
    linarith only [h, hHq, hOut, hq]
  have hbiasScale : 2 / q ≤ Q⁻¹ / 4 := by
    rw [show Q⁻¹ / 4 = 1 / (4 * Q) by field_simp,
      div_le_div_iff₀ hq0 (show 0 < 4 * Q by positivity)]
    linarith only [hdomQ]
  have hErrForCells (R' : ShortInterval) (n : ℕ) (cells : Fin n → ShortInterval)
      (hR' : R' = ⟨0, H * Y i / T⟩)
      (hCells : SpSeparatedSpec.IsSeparated R' ell 2 1 cells) :
      (∑ z, SpSeparatedSpec.separatedCorrelation.{u,v} D k q ell W (cells z)) / R'.length ≤
        1 / (96 * H * q ^ 3) := by
    let t : ℕ := 2 ^ j
    have htT : (t : ℝ) = T := by simp [t, T]
    have ht1 : 1 ≤ t := Nat.one_le_pow j 2 (by decide)
    have hr : R' = ⟨0, H * Y i / (t : ℝ)⟩ := by rw [htT, hR']
    have hUpper : (t : ℝ) ≤ L (X i) ^ B := by rw [htT]; exact hBinMax
    have hbnd := hiSep t ht1 hUpper ell (by simpa only [Real.rpow_one] using hEllLo) hEllHi n cells
      ((hr ▸ hCells) : SpSeparatedSpec.IsSeparated ⟨0, H * Y i / (t : ℝ)⟩ ell 2 1 cells)
    change _ / (⟨0, H * Y i / (t : ℝ)⟩ : ShortInterval).length ≤ _ at hbnd
    rw [← hr] at hbnd
    apply hbnd.trans
    have htarget : 0 < 96 * H * q ^ 3 := by positivity
    apply (le_div_iff₀ htarget).mpr
    change 96 * H * q ^ 3 ≤ Qout at hSepDom
    have hEq : Real.exp (-(tStar (X i) ^ (F + 2))) = Qout⁻¹ := Real.exp_neg _
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hSepDom (inv_nonneg.mpr hQout0.le)).trans_eq
      (inv_mul_cancel₀ hQout0.ne')
  -- Compare the tests in each dense cell with the weight removed.
  obtain ⟨cells, members, hcells⟩ := cell_output I success W (ρ i) A D k T (Y i) h' lo hi q q Qout
    hT hh hY hlo hhi hN hLarge hq hq hOut hdisj hlist hw₀ hiρ.1
    (fun e he => (hSuccessProp e he).2.1) hCount hvarpi hellSize hmasked
    (fun e he => hbiasScale.trans (hSuccessProp e he).2.2.2.1) hErrForCells
  refine ⟨j, hBinMin, hBinMax, success, ?_, ?_, cells, members, hcells⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hq0 hqOut).trans hCount
  · intro e he
    obtain ⟨hR, hbin, hmean, hBias, hn⟩ := hSuccessProp e he
    refine ⟨hR, hbin, hmean, ?_, hn⟩
    have hqQout : 4 * Q ≤ Qout := by linarith only [hQ, hdomQ, hqOut]
    have hInv := (inv_le_inv₀ hQout0 (show 0 < 4 * Q by positivity)).2 hqQout
    rw [show (4 * Q)⁻¹ = Q⁻¹ / 4 by rw [mul_inv, div_eq_mul_inv, mul_comm]] at hInv
    exact hInv.trans hBias

end

end OrdinaryV89.SpectralCells
