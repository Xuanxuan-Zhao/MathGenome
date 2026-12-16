import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredDense
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredRecovery
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.CentredDense

open OrdinaryV89 AffineRecords AffinePredictionSpec
open AffineFieldsSpec (shiftAt)
open AffineLargeCorrelationSpec (predictedArray)
open VaryingRecordsSpec (Model)
open CentredDenseSpec

open private prefix_ac from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private norm_weight from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover
open private site_measurable site_bound from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CentredRecovery
open private norm_prod_sub_le inWord toNat_lt_of_inWord outside shifted_sum_le zeroExtend_bounded
  norm_predictedArray predictionArrays probability integrable_discrepancy
  integrable_row integrable_prime prime_integral prime_nonneg prime_mono prime_const
  prime_norm_sub_le row_norm_sub_le boundary boundary_integrable boundaryCost boundary_prime_le
  predictedRow predictedRow_integrable fullCorrelation_bounded phase_integral prime_nonempty
  largeError largeError_nonneg largeError_le
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
open private power_mean blockMoment_bounds
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeBlocks

noncomputable section

set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk} {Aux : Type} [MeasurableSpace Aux]
  {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
  {μ : ℂ} (hμ : ‖μ‖ ≤ 1)
  {h : Fin k → ℤ} (hh : Function.Injective h)
  (h₀ : ∀ j : Fin k, j.val = 0 → h j = 0)

local notation "letter" => CentredSpec.projectedReading A μ
local notation "site" => CentredRecoverySpec.siteProduct A μ h hh h₀

private theorem discrepancy_le (D : VectorPrediction A 1 B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val) :
    CentredSpec.discrepancy μ hμ D x i ≤ AffinePredictionSpec.discrepancy D x i := by
  apply Finset.sum_le_sum
  intro j _
  -- The decoder and shifted reading subtract the same phase times the centre.
  have hp := (CentredProjection.phases_fixed A 1 (i.val : ℤ) x.1).2
  change ‖CentredSpec.centreValue μ j (x.1.val.2.2.1 j : ℂ) (word D x j i) -
      CentredSpec.centreValue μ j ((shiftAt A (i.val : ℤ) x.1).val.2.2.1 j : ℂ)
        (AffineFieldsSpec.shiftedProjectedReading A j i.val x.1)‖ ≤ _
  rw [hp]
  by_cases hj : j.val = 0
  · simp only [CentredSpec.centreValue, hj, ite_true, ← sub_div, sub_sub_sub_cancel_right,
      norm_div, Complex.norm_ofNat]
    linarith [norm_nonneg (word D x j i - AffineFieldsSpec.shiftedProjectedReading A j i.val x.1)]
  · simp only [CentredSpec.centreValue, hj, ite_false, le_refl]

include hμ in
private theorem bounded_letters (D : VectorPrediction A 1 B P J ν) :
    ∀ᵐ x ∂law A P ν, ∀ (j : Fin k) (s : ℤ), ‖letter j (shiftAt A s x.1)‖ ≤ 1 := by
  refine (AffinePrediction.law_fst D.context).quasiMeasurePreserving.ae
    (p := fun y => ∀ (j : Fin k) (s : ℤ), ‖letter j (shiftAt A s y)‖ ≤ 1) ?_
  filter_upwards [(prefix_ac A (cutoff P)).ae_le
    (CentredProjection.reading_properties A μ hμ true false).2] with y hy j s
  exact (hy j 1 s).1

private def recoveredRow (q : Nat.Primes) (x : Sample k Aux) : ℂ :=
  rowMean ℂ P J q (A.prefixModel.z x.1) (fun i => site q i.val x.1)

include hμ in
private theorem recoveredRow_integrable (D : VectorPrediction A 1 B P J ν) (q : Nat.Primes) :
    Integrable (recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀ q) (law A P ν) := by
  letI := probability (d := CentredSpec.correlationData h hh h₀) D.context
  unfold recoveredRow
  apply integrable_row q
  intro i
  refine Integrable.of_bound
    (((site_measurable A μ hμ h hh h₀ q i.val).mono_ac
      (prefix_ac A (cutoff P))).comp_measurePreserving (AffinePrediction.law_fst D.context)) 1 ?_
  exact (AffinePrediction.law_fst D.context).quasiMeasurePreserving.ae
    ((prefix_ac A (cutoff P)).ae_le (site_bound A μ hμ h hh h₀ q i.val))

private theorem replacement_on_row (D : VectorPrediction A 1 B P J ν)
    (q : Nat.Primes) (x : Sample k Aux)
    (hx : ∀ j s, ‖letter j (shiftAt A s x.1)‖ ≤ 1) :
    ‖predictedRow (d := CentredSpec.correlationData h hh h₀)
        (CentredSpec.centrePrediction μ hμ D) q x -
      recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀ q x‖ ≤
      rowMean ℝ P J q (A.prefixModel.z x.1) (AffinePredictionSpec.discrepancy D x) +
        ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1) ((q.val : ℤ) * h j) := by
  classical
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  let L := (P * J).val
  let z := A.prefixModel.z x.1
  let R := CodingRowsSpec.rowIndices L q.val z
  let s (j : Fin k) : ℤ := q.val * h j
  let f (j : Fin k) (i : Fin L) :=
    ‖word (CentredSpec.centrePrediction μ hμ D) x j i - letter j (shiftAt A i.val x.1)‖
  let t (j : Fin k) (i : Fin L) : ℤ := i.val + s j
  -- A signed translate stays in the same prime row. Charge sites outside the word separately.
  let e (j : Fin k) (i : Fin L) :=
    if hi : inWord L (t j i) then f j ⟨(t j i).toNat, toNat_lt_of_inWord hi⟩ else 0
  let b (j : Fin k) (i : Fin L) : ℝ := if i ∈ outside L (s j) then 1 else 0
  have hsite (i : Fin L) :
      ‖predictedArray (CentredSpec.correlationData h hh h₀) (CentredSpec.centrePrediction μ hμ D) (D.context.message x) x q i - site q i.val x.1‖ ≤
        ∑ j, (e j i + b j i) := by
    unfold predictedArray CentredRecoverySpec.siteProduct
    rw [← mul_sub, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (norm_weight A (CentredSpec.correlationData h hh h₀) q i.val x.1)).trans
    refine (norm_prod_sub_le Finset.univ _ _
      (fun j => zeroExtend_bounded ((CentredSpec.centrePrediction μ hμ D).decode_bounded _ x j) (t j i))
      (fun j => hx j (t j i))).trans (Finset.sum_le_sum fun j _ => ?_)
    change ‖zeroExtendWord (word (CentredSpec.centrePrediction μ hμ D) x j) (t j i) - letter j (shiftAt A (t j i) x.1)‖ ≤ _
    by_cases hi : inWord L (t j i)
    · have hn : i ∉ outside L (s j) := by simpa [outside, t] using hi
      have hlt : (t j i).toNat < (P * J).val := toNat_lt_of_inWord hi
      simp only [e, dite_eq_left hi, b, ite_eq_right hn, add_zero, zeroExtendWord, ite_eq_left hi.1,
        dite_eq_left hlt, f, Int.toNat_of_nonneg hi.1, le_refl]
    · have hn : i ∈ outside L (s j) := by simpa [outside, t] using hi
      have hz : zeroExtendWord (word (CentredSpec.centrePrediction μ hμ D) x j) (t j i) = 0 := by
        unfold zeroExtendWord
        split_ifs with hnon hlt
        · exact (hi ⟨hnon, by omega⟩).elim
        all_goals rfl
      simpa only [e, dite_eq_right hi, b, ite_eq_left hn, hz, zero_sub, norm_neg, zero_add] using hx j (t j i)
  change ‖rowMean ℂ P J q z _ - rowMean ℂ P J q z _‖ ≤ _
  refine (row_norm_sub_le q z _ _).trans ?_
  unfold boundary rowMean CodingRowsSpec.rowAverage
  change ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, _) ≤
    ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, AffinePredictionSpec.discrepancy D x i) +
      ∑ j, ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, b j i)
  rw [← Finset.mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => hsite i).trans ?_) (by positivity)
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := R) (f := fun i j => b j i)]
  apply add_le_add_left
  calc
    ∑ i ∈ R, ∑ j, e j i = ∑ j, ∑ i ∈ R, e j i := Finset.sum_comm
    _ ≤ ∑ j, ∑ i ∈ R, f j i := Finset.sum_le_sum fun j _ =>
      shifted_sum_le q z (h j) (f j) (fun _ => norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => discrepancy_le hμ D x i

private def rowExpectation (F : Nat.Primes → Sample k Aux → ℂ) : ℂ :=
  ∫ x, primeMean ℂ (largePrimes P) (fun q => F q x) ∂law A P ν

private theorem replacement_bound (D : VectorPrediction A 1 B P J ν) :
    let d := CentredSpec.correlationData h hh h₀
    ‖rowExpectation (A := A) (P := P) (ν := ν)
        (predictedRow (d := d) (CentredSpec.centrePrediction μ hμ D)) -
      rowExpectation (A := A) (P := P) (ν := ν)
        (recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀)‖ ≤
      largeError (d := d) D + boundaryCost d J := by
  let d := CentredSpec.correlationData h hh h₀
  let V := largePrimes P
  let W := CentredSpec.centrePrediction μ hμ D
  let R := predictedRow (d := d) W
  let Z := recoveredRow (A := A) (P := P) (J := J) (μ := μ) (Aux := Aux) hh h₀
  let E (q : Nat.Primes) (x : Sample k Aux) :=
    rowMean ℝ P J q (A.prefixModel.z x.1) (AffinePredictionSpec.discrepancy D x)
  let H (q : Nat.Primes) (x : Sample k Aux) :=
    ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1) ((q.val : ℤ) * h j)
  have eInt (q : Nat.Primes) : Integrable (E q) (law A P ν) :=
    integrable_row q _ (integrable_discrepancy (d := d) D)
  have hInt (q : Nat.Primes) : Integrable (H q) (law A P ν) :=
    integrable_finsetSum _ fun j _ => boundary_integrable (d := d) D.context q _
  have hMean : (∫ x, primeMean ℝ V (fun q => H q x) ∂law A P ν) ≤ boundaryCost d J := by
    rw [prime_integral V H (fun q _ => hInt q), ← prime_const V (prime_nonempty P) (boundaryCost d J)]
    exact prime_mono fun q hq => boundary_prime_le (d := d) D.context q hq
  have hR := integrable_prime (A := A) (P := P) (ν := ν) V R
    (fun q _ => predictedRow_integrable (d := d) W q)
  have hZ := integrable_prime (A := A) (P := P) (ν := ν) V Z
    (fun q _ => recoveredRow_integrable hμ hh h₀ D q)
  have hE := integrable_prime V E (fun q _ => eInt q)
  have hH := integrable_prime V H (fun q _ => hInt q)
  change ‖(∫ x, primeMean ℂ V (fun q => R q x) ∂law A P ν) -
      (∫ x, primeMean ℂ V (fun q => Z q x) ∂law A P ν)‖ ≤ _
  rw [← integral_sub hR hZ]
  refine (norm_integral_le_of_norm_le (hE.add hH) ?_).trans ?_
  · filter_upwards [bounded_letters hμ D] with x hx
    calc
      _ ≤ primeMean ℝ V (fun q => ‖R q x - Z q x‖) := prime_norm_sub_le V _ _
      _ ≤ primeMean ℝ V (fun q => E q x + H q x) :=
        prime_mono fun q _ => replacement_on_row hμ hh h₀ D q x hx
      _ = _ := by
        unfold primeMean
        rw [Finset.sum_add_distrib, mul_add]
        rfl
  · calc
      _ = (∫ x, primeMean ℝ V (fun q => E q x) ∂law A P ν) +
          (∫ x, primeMean ℝ V (fun q => H q x) ∂law A P ν) := integral_add hE hH
      _ ≤ _ := add_le_add_right hMean _

include hμ in
private theorem recovered_lower (D : VectorPrediction A 1 B P J ν) :
    ‖CentredSpec.correlation A μ h‖ / 2 ≤
      ‖rowExpectation (A := A) (P := P) (ν := ν)
        (recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀)‖ := by
  letI := D.context.auxiliary_probability
  let V := largePrimes P
  let γ := CentredSpec.correlation A μ h
  let c (q : Nat.Primes) : ℝ := (q.val : ℝ) / (2 * (P.val : ℝ))
  have hc : ∀ q ∈ V, (1 : ℝ) / 2 ≤ c q := by
    intro q hq
    have hq' : (P.val : ℝ) ≤ q.val := by
      exact_mod_cast ((AffinePrediction.memLargePrimes P q).mp hq).1.le
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have ha : 1 / 2 ≤ primeMean ℝ V c := by
    rw [← prime_const V (prime_nonempty P) (1 / 2 : ℝ)]
    exact prime_mono hc
  have hp : rowExpectation (A := A) (P := P) (ν := ν)
        (recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀) = (primeMean ℝ V c : ℂ) * γ := by
    unfold rowExpectation
    rw [prime_integral V _ (fun q _ => recoveredRow_integrable hμ hh h₀ D q)]
    have hrec (q : Nat.Primes) (hq : q ∈ V) :
        (∫ x, recoveredRow (A := A) (P := P) (J := J) (μ := μ) hh h₀ q x ∂law A P ν) =
          (c q : ℂ) * γ := by
      push_cast [c]
      exact CentredRecovery.recover_correlation A μ hμ h hh h₀ P J ν q hq
    unfold primeMean
    rw [Finset.sum_congr rfl hrec, ← Finset.sum_mul, ← mul_assoc]
    dsimp [c]
    push_cast
    rfl
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [div_eq_mul_inv, mul_comm ‖γ‖]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using ha) (norm_nonneg _)

private theorem lower_of_errors (Z R F : ℂ) (target firstError secondError y : ℝ)
    (hZ : target ≤ ‖Z‖) (hR : ‖R - Z‖ ≤ firstError) (hF : ‖R - F‖ ≤ secondError)
    (hy : firstError + secondError < target - y) : y ≤ ‖F‖ := by
  have h₁ := norm_sub_norm_le Z R
  rw [norm_sub_rev Z R] at h₁
  have h₂ := norm_sub_norm_le R F
  linarith

theorem lowerCorrelation : lowerCorrelationStatement := by
  intro k hk A μ hμ h hh h₀ B P J D hD
  obtain ⟨hB, hP, hJ, hErr, M, hM, hRate⟩ := hD
  let ν := fun n => (D n).auxiliaryLaw
  let W := fun n => CentredSpec.centrePrediction μ hμ (D n).vector
  -- The array is measurable in the background for each hypothetical message.
  have hphase := AffinePhaseAverage.phaseAverage A 1 B hB (fun n => (D n).Aux) P J ν
    (fun n => (W n).context)
    (fun n => predictionArrays (d := CentredSpec.correlationData h hh h₀) (W n)) M hP hJ hM hRate
    ⟨1, fun n => ae_of_all _ fun x q i => norm_predictedArray (d := CentredSpec.correlationData h hh h₀) (W n) _ x q i⟩ true
  have hlarge : Tendsto (fun n => largeError (d := CentredSpec.correlationData h hh h₀) (D n).vector) atTop (𝓝 0) :=
    squeeze_zero (fun n => largeError_nonneg (d := CentredSpec.correlationData h hh h₀) (D n).vector)
      (fun n => largeError_le (d := CentredSpec.correlationData h hh h₀) (D n).vector) hErr
  have hboundary : Tendsto (fun n => boundaryCost (CentredSpec.correlationData h hh h₀) (J n)) atTop (𝓝 0) := by
    unfold boundaryCost
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hJ)
  have herror := (hlarge.add hboundary).add hphase
  simp only [add_zero] at herror
  refine (le_liminf_iff'
    (isCoboundedUnder_ge_of_le (x := 1) atTop (fun n => fullCorrelation_bounded (d := CentredSpec.correlationData h hh h₀) (W n)))
    (isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩)).2 ?_
  intro y hy
  filter_upwards [(tendsto_order.mp herror).2 _ (sub_pos.mpr hy)] with n hn
  let d := CentredSpec.correlationData h hh h₀
  let Z := rowExpectation (A := A) (P := P n) (ν := ν n)
    (recoveredRow (A := A) (P := P n) (J := J n) (μ := μ) hh h₀)
  let R := rowExpectation (A := A) (P := P n) (ν := ν n) (predictedRow (d := d) (W n))
  let F := CentredSpec.fullCorrelation μ hμ h hh h₀ (D n).vector
  change y ≤ ‖F‖
  exact lower_of_errors Z R F _ _ _ y
    (recovered_lower hμ hh h₀ (D n).vector)
    (replacement_bound hμ hh h₀ (D n).vector)
    (phase_integral (d := d) (W n)) hn

theorem dense : denseStatement := by
  intro k hk h hh h₀
  -- Choose the finite-estimate constant before fixing either prime scale.
  obtain ⟨C, P₀, hC, hblocks⟩ := AffineLargeBlocks.largeBlocks hk h 1 hh h₀
  refine ⟨C, hC, ?_⟩
  intro A μ hμ γ hγ hγne B P J D hD
  have hlow := lowerCorrelation A μ hμ h hh h₀ B P J D hD
  rw [hγ] at hlow
  let L (n : ℕ) := ‖CentredSpec.fullCorrelation μ hμ h hh h₀ (D n).vector‖
  let r : ℕ := 2 ^ k
  let F (t : ℝ) := (max 0 t / C) ^ r
  have hF : Monotone F := fun _ _ hab =>
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (max_le_max_left _ hab) hC.le) _
  have hcont : Continuous F := by unfold F; fun_prop
  have hLcob := isCoboundedUnder_ge_of_le (x := 1) atTop (fun n =>
    fullCorrelation_bounded (d := CentredSpec.correlationData h hh h₀) (CentredSpec.centrePrediction μ hμ (D n).vector))
  have hLbelow : IsBoundedUnder (· ≥ ·) atTop L :=
    isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩
  refine ⟨by positivity, ?_⟩
  calc
    (‖γ‖ / (2 * C)) ^ r = F (‖γ‖ / 2) := by
      dsimp only [F]
      rw [max_eq_right (by positivity), div_div]
    _ ≤ F (liminf L atTop) := hF hlow
    _ = liminf (F ∘ L) atTop :=
      hF.map_liminf_of_continuousAt L hcont.continuousAt hLcob hLbelow
    _ ≤ _ := by
      apply liminf_le_liminf
      · filter_upwards [tendsto_atTop.mp hD.2.1 P₀] with n hn
        let W := CentredSpec.centrePrediction μ hμ (D n).vector
        have hn₀ : 0 ≤ L n := norm_nonneg _
        have hb := (hblocks A (CentredSpec.correlationData h hh h₀) rfl rfl).1 W hn
        change L n ≤ C * AffineLargeBlocksSpec.blockMoment W (by omega) 1 at hb
        have hle : L n / C ≤ AffineLargeBlocksSpec.blockMoment W (by omega) 1 :=
          (div_le_iff₀ hC).2 (by rwa [mul_comm])
        change F (L n) ≤ _
        dsimp only [F]
        rw [max_eq_right hn₀]
        exact (pow_le_pow_left₀ (div_nonneg hn₀ hC.le) hle r).trans (power_mean W (by omega) r)
      · exact isBoundedUnder_of ⟨0, fun n => by dsimp [F]; positivity⟩
      · exact isCoboundedUnder_ge_of_le (x := 1) atTop
          (fun n => (blockMoment_bounds (CentredSpec.centrePrediction μ hμ (D n).vector) (by omega) r).2)

end

end ShiftLimits.Mixing.CentredDense
