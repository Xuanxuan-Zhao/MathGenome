import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators

namespace LocalUniformity.Responses

noncomputable section

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

export ResponsesSpec (Label Residues Rows Sample)

abbrev residueLaw : ResponsesSpec.residueLawType := @ResponsesSpec.residueLaw
abbrev sampleLaw : ResponsesSpec.sampleLawType := @ResponsesSpec.sampleLaw
abbrev sampleSize : ResponsesSpec.sampleSizeType := @ResponsesSpec.sampleSize
abbrev absent : ResponsesSpec.absentType := @ResponsesSpec.absent
abbrev empiricalLaw : ResponsesSpec.empiricalLawType := @ResponsesSpec.empiricalLaw
abbrev grid : ResponsesSpec.gridType := @ResponsesSpec.grid
abbrev progressionIndex : ResponsesSpec.progressionIndexType := @ResponsesSpec.progressionIndex
abbrev gridIndicator : ResponsesSpec.gridIndicatorType := @ResponsesSpec.gridIndicator
abbrev windowSize : ResponsesSpec.windowSizeType := @ResponsesSpec.windowSize
abbrev ClippedWeight : ResponsesSpec.ClippedWeightType := @ResponsesSpec.ClippedWeight
abbrev CutoffBounds : ResponsesSpec.CutoffBoundsType := @ResponsesSpec.CutoffBounds
abbrev countWeight : ResponsesSpec.countWeightType := @ResponsesSpec.countWeight
abbrev Count : ResponsesSpec.CountType := @ResponsesSpec.Count
abbrev ControlledFamilyAt : ResponsesSpec.ControlledFamilyAtType := @ResponsesSpec.ControlledFamilyAt
abbrev response : ResponsesSpec.responseType := @ResponsesSpec.response
abbrev absoluteMass : ResponsesSpec.absoluteMassType := @ResponsesSpec.absoluteMass
abbrev empiricalResponse : ResponsesSpec.empiricalResponseType := @ResponsesSpec.empiricalResponse
abbrev massConstant : ResponsesSpec.massConstantType := @ResponsesSpec.massConstant
abbrev clippedResponse : ResponsesSpec.clippedResponseType := @ResponsesSpec.clippedResponse

theorem residueLaw_probability : ResponsesSpec.residueLawStatement := by
  classical
  intro primes hp
  constructor
  · intro r hr
    exact Finset.prod_nonneg fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  · unfold ResponsesSpec.residueLaw
    rw [← Fintype.prod_sum (fun (p : Label primes) (_ : Fin p.val) => (p.val : ℝ)⁻¹)]
    apply Finset.prod_eq_one
    intro p _
    have hp0 : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp p.val p.property).ne_zero
    simp [hp0]

theorem sampleLaw_probability : ResponsesSpec.sampleLawStatement := by
  classical
  intro primes m ν hν
  constructor
  · intro s hs
    exact Finset.prod_nonneg fun j _ => hν.1 (s j).val (s j).property
  · unfold ResponsesSpec.sampleLaw
    rw [← Fintype.prod_sum (fun (_ : Fin m) (p : Label primes) => ν p.val)]
    rw [Finset.sum_coe_sort primes ν, hν.2, Finset.prod_const_one]

theorem empiricalLaw_eq_zero_of_absent : ResponsesSpec.empiricalAbsentStatement := by
  intro primes m s q hq
  have hempty : (Finset.univ.filter fun j : Fin m => (s j).val = q.val) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hq ⟨j, Subtype.ext (Finset.mem_filter.mp hj).2⟩
  unfold ResponsesSpec.empiricalLaw
  rw [hempty]
  simp

theorem empiricalResponse_congr : ResponsesSpec.empiricalResponseCongrStatement := by
  classical
  intro primes m N s ρ ρ' a a' Wc q r B hρ ha
  unfold ResponsesSpec.empiricalResponse ResponsesSpec.response
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : ResponsesSpec.absent s p
  · have hz := empiricalLaw_eq_zero_of_absent primes m s p h
    simp [hz]
  · have hmem : p ∈ Set.range s := Classical.not_not.mp h
    obtain ⟨j, rfl⟩ := hmem
    rw [hρ j, ha j]

theorem controlledFamily_oneBounded : ResponsesSpec.controlledFamilyStatement := by
  intro k factors t C tests htests B hB
  rcases htests B hB with h | ⟨f, hf, hprod⟩
  · exact Controlled.test_oneBounded _ _ _ _ _ h
  · intro n
    rw [hprod]
    refine (Finset.norm_prod_le _ _).trans ?_
    calc
      (∏ j, ‖f j n‖) ≤ ∏ _ : Fin factors, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
          Controlled.test_oneBounded _ _ _ _ _ (hf j) n
      _ = 1 := Finset.prod_const_one

theorem windowSize_sub_length : ResponsesSpec.windowSizeStatement := by
  intro I hI
  have hfloor : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := Int.floor_mono (by linarith)
  have hcast : (ResponsesSpec.windowSize I : ℝ) =
      (⌊I.v + I.length⌋ : ℝ) - (⌊I.v⌋ : ℝ) := by
    change ((Finset.Ioc ⌊I.v⌋ ⌊I.v + I.length⌋).card : ℝ) = _
    exact_mod_cast Int.card_Ioc_of_le _ _ hfloor
  rw [hcast, abs_le]
  have hv₁ := Int.floor_le I.v
  have hv₂ := Int.sub_one_lt_floor I.v
  have hw₁ := Int.floor_le (I.v + I.length)
  have hw₂ := Int.sub_one_lt_floor (I.v + I.length)
  constructor <;> linarith

/-- Every current label fits in the integer window, uniformly on the adopted local scales. -/
theorem prime_le_windowSize_eventually {ι : Type*} {l : Filter ι} {t h P X Z : ι → ℝ}
    {primes : ι → Finset ℕ} {ν : ι → ℕ → ℝ} {a b : ℝ} {J : ℕ}
    {V : ι → ℕ → ℝ → ℝ} (hs : QuantSpec.LocalScale l t h P X primes ν)
    (hV : QuantSpec.IntervalRegime l h P X Z a b J V) :
    ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ z ∈ QuantSpec.locationRange (Z i) a b,
      ∀ q ∈ primes i, q ≤ ResponsesSpec.windowSize ⟨z, V i j z⟩ := by
  obtain ⟨_, _, _, c, d, B, hc, _, _, hlength⟩ := hV
  obtain ⟨hgrowth, C₀, _, hbands⟩ := hs
  have hlarge : ∀ᶠ i in l, 3 / c ≤ h i := by
    filter_upwards [hgrowth.2.1, hgrowth.1.eventually_ge_atTop (Real.log (3 / c)),
      log_h_ge_rpow hgrowth 1] with i hpos ht hlog
    rw [Real.rpow_one] at hlog
    exact (Real.log_le_log_iff (by positivity) (zero_lt_one.trans hpos.1)).mp (ht.trans hlog)
  filter_upwards [hgrowth.2.1, hbands, hlength, hlarge] with i hp hband hlen hlarge
  intro j hj hjJ z hz q hq
  have hVlo := ((hlen.2.2.2.2 j hj hjJ).1 z hz).1
  have hpow : P i ≤ P i ^ j := by simpa using pow_le_pow_right₀ hp.2.le hj
  have hthree : 3 ≤ c * h i := by
    simpa only [mul_comm c (h i)] using (div_le_iff₀ hc).mp hlarge
  have hscale : 3 * P i ≤ V i j z := calc
    3 * P i ≤ (c * h i) * P i := mul_le_mul_of_nonneg_right hthree (by linarith [hp.2])
    _ ≤ (c * h i) * P i ^ j := mul_le_mul_of_nonneg_left hpow (by linarith)
    _ = c * (h i * P i ^ j) := mul_assoc ..
    _ ≤ V i j z := hVlo
  have hnonneg : 0 ≤ V i j z := by linarith [hp.2]
  have hround := (abs_le.mp (windowSize_sub_length ⟨z, V i j z⟩ hnonneg)).1
  have hqP := (hband.2.2.1.2 q hq).2.2.1
  apply (Nat.cast_le (α := ℝ)).mp
  change -(1 : ℝ) ≤ (ResponsesSpec.windowSize ⟨z, V i j z⟩ : ℝ) - V i j z at hround
  linarith [hp.2]

theorem mem_grid : ResponsesSpec.memGridStatement := by
  intro N p r i
  rw [ResponsesSpec.grid, Finset.mem_filter]
  refine and_congr_right fun hi => ?_
  have hip : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hip
  have hmod : (i - 1) % p = r.val ↔ i - 1 ≡ r.val [MOD p] := by
    simp [Nat.ModEq, Nat.mod_eq_of_lt r.isLt]
  rw [hmod]
  constructor
  · intro h
    simpa only [hi'] using h.add_right 1
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [hi'] using h

theorem progressionIndex_eq : ResponsesSpec.progressionIndexStatement := by
  intro N p r i hi
  have hmem := Finset.mem_filter.mp hi
  have hip : 1 ≤ i := (Finset.mem_Icc.mp hmem.1).1
  have h := Nat.mod_add_div (i - 1) p
  rw [hmem.2] at h
  change (i : ℤ) = (r.val : ℤ) + 1 + (p : ℤ) * (((i - 1) / p : ℕ) : ℤ)
  have h' : (i - 1 : ℕ) + 1 = i := Nat.sub_add_cancel hip
  have hadd : r.val + 1 + p * ((i - 1) / p) = i := by omega
  exact_mod_cast hadd.symm

private theorem card_grid_le (N p : ℕ) (r : Fin p) :
    (ResponsesSpec.grid N p r).card ≤ N / p + 1 := by
  rw [← Finset.card_range (N / p + 1)]
  apply Finset.card_le_card_of_injOn (fun i => (i - 1) / p)
  · intro i hi
    have hiN : i ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.sub_le i 1).trans hiN))
  · intro i hi j hj hij
    have h_i := progressionIndex_eq N p r i hi
    have h_j := progressionIndex_eq N p r j hj
    have h_idx : ResponsesSpec.progressionIndex p i = ResponsesSpec.progressionIndex p j := by
      exact congrArg (fun n : ℕ => (n : ℤ)) hij
    rw [h_idx, ← h_j] at h_i
    exact Int.ofNat.inj h_i

theorem norm_response_le_absoluteMass : ResponsesSpec.normResponseStatement := by
  intro primes N ν ρ Wc a q r B
  unfold ResponsesSpec.response ResponsesSpec.absoluteMass
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, conjugate, norm_star, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans (by simp only [norm_smul]; exact le_rfl)

theorem absoluteMass_le_length_bound : ResponsesSpec.absoluteMassLengthStatement := by
  classical
  intro primes N ν ρ Wc a q r B D₀ D₁ hD₀ hD₁ hν hW hcount ha hB
  have hsummand (i : ℕ) (hi : i ∈ ResponsesSpec.grid N q.val r) :
      ‖Wc i‖ * ‖B (ResponsesSpec.progressionIndex q.val i)‖ *
        (∑ p ∈ Finset.univ.erase q,
          ‖ν p.val * p.val * ResponsesSpec.gridIndicator p.val (ρ p) i‖ *
            ‖a p (ResponsesSpec.progressionIndex p.val i)‖) ≤ D₀ * D₁ := by
    have hiN := (Finset.mem_filter.mp hi).1
    have hw : ‖Wc i‖ ≤ D₀ := by
      rw [Real.norm_of_nonneg (hW i hiN).1]
      exact (hW i hiN).2
    have hc (p : Label primes) :
        0 ≤ ν p.val * p.val * ResponsesSpec.gridIndicator p.val (ρ p) i := by
      apply mul_nonneg (mul_nonneg (hν p.val p.property) (Nat.cast_nonneg _))
      unfold ResponsesSpec.gridIndicator
      split <;> positivity
    apply mul_le_mul (le_trans
      (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)) (by simpa using hw))
    · calc
        _ ≤ ∑ p ∈ Finset.univ.erase q,
            ν p.val * p.val * ResponsesSpec.gridIndicator p.val (ρ p) i := by
          apply Finset.sum_le_sum
          intro p _
          rw [Real.norm_of_nonneg (hc p)]
          simpa using mul_le_mul_of_nonneg_left (ha p _) (hc p)
        _ ≤ ResponsesSpec.countWeight ν ρ i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun p _ _ => hc p)
        _ ≤ D₁ := hcount i hiN
    · positivity
    · exact hD₀
  unfold ResponsesSpec.absoluteMass
  have hscale : 0 ≤ (q.val : ℝ) / N := by positivity
  have hcard : ((ResponsesSpec.grid N q.val r).card : ℝ) ≤ (N : ℝ) / q.val + 1 := by
    exact (by exact_mod_cast card_grid_le N q.val r :
      ((ResponsesSpec.grid N q.val r).card : ℝ) ≤ ((N / q.val : ℕ) : ℝ) + 1).trans
        (add_le_add_left (Nat.cast_div_le (α := ℝ) (m := N) (n := q.val)) 1)
  have hsize : (q.val : ℝ) / N * ((N : ℝ) / q.val + 1) ≤ 1 + (q.val : ℝ) / N := by
    by_cases hN : N = 0
    · simp [hN]
    · have hq : q.val ≠ 0 := (Nat.zero_lt_of_lt r.isLt).ne'
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hqr : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      apply le_of_eq
      field_simp
  calc
    _ ≤ (q.val : ℝ) / N * ∑ _ ∈ ResponsesSpec.grid N q.val r, D₀ * D₁ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsummand) hscale
    _ = ((q.val : ℝ) / N * (ResponsesSpec.grid N q.val r).card) * (D₀ * D₁) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hcard hscale).trans hsize) (mul_nonneg hD₀ hD₁)

theorem absoluteMass_le : ResponsesSpec.absoluteMassStatement := by
  intro primes N ν ρ Wc a q r B D₀ D₁ hqN hD₀ hD₁ hν hW hcount ha hB
  have hq : 0 < q.val := Nat.zero_lt_of_lt r.isLt
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (hq.trans_le hqN)
  have hratio : (q.val : ℝ) / N ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr hqN)
  refine (absoluteMass_le_length_bound primes N ν ρ Wc a q r B D₀ D₁
    hD₀ hD₁ hν hW hcount ha hB).trans ?_
  apply mul_le_mul_of_nonneg_right _ hD₁
  apply mul_le_mul_of_nonneg_right _ hD₀
  unfold ResponsesSpec.massConstant
  linarith

end

end LocalUniformity.Responses
