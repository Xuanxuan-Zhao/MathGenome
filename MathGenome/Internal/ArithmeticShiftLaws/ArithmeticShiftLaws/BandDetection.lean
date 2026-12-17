import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BalancedColour
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencySet
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealFourier
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BandDetection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory Filter

namespace ArithmeticShiftLaws.BandDetection

open BandDetectionSpec BalancedColour.Specs FrequencySetSpec

noncomputable section
open Classical

private theorem bandMass_nonneg (B : Finset ℕ) : 0 ≤ bandMass B := by
  unfold bandMass
  positivity

private theorem bandMass_mono {A B : Finset ℕ} (h : A ⊆ B) : bandMass A ≤ bandMass B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => by positivity)

private theorem colourBand_sum {P : Finset ℕ} {k : ℕ} (colour : P → Fin k) (i : Fin k)
    (N : ℕ) (a α : ℝ) (hP : ∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) :
    bandMass (primeBand (colourPrimes colour i) N a α) =
      ∑ p : P, ((ColourBlock.Specs.initialWeight ((N : ℝ) ^ α) p -
        ColourBlock.Specs.initialWeight ((N : ℝ) ^ a) p) / (p.val : ℝ)) *
          (if colour p = i then 1 else 0) := by
  classical
  unfold bandMass primeBand colourPrimes
  rw [Finset.filter_map, Finset.sum_map, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  have hp := hP p p.property
  by_cases h : (p.val : ℝ) ≤ (N : ℝ) ^ a
  · by_cases hi : colour p = i <;> simp [ColourBlock.Specs.initialWeight, h, hi, hp, not_lt_of_ge h]
  · by_cases hi : colour p = i <;> simp [ColourBlock.Specs.initialWeight, h, hi, hp, lt_of_not_ge h]

private theorem poolBand_sum {P : Finset ℕ} (N : ℕ) (a α : ℝ)
    (hP : ∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) :
    bandMass (primeBand P N a α) =
      ∑ p : P, (ColourBlock.Specs.initialWeight ((N : ℝ) ^ α) p -
        ColourBlock.Specs.initialWeight ((N : ℝ) ^ a) p) / (p.val : ℝ) := by
  unfold bandMass primeBand
  rw [Finset.sum_filter, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro p _
  have hp := hP p p.property
  by_cases h : (p.val : ℝ) ≤ (N : ℝ) ^ a
  · simp [ColourBlock.Specs.initialWeight, h, hp, not_lt_of_ge h]
  · simp [ColourBlock.Specs.initialWeight, h, hp, lt_of_not_ge h]

private theorem band_discrepancy {P : Finset ℕ} {k : ℕ} (colour : P → Fin k) (i : Fin k)
    (N : ℕ) (a α : ℝ) (hP : ∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) :
    bandMass (primeBand (colourPrimes colour i) N a α) -
      (1 / (k : ℝ)) * bandMass (primeBand P N a α) =
      ColourBlock.Specs.discrepancy colour i (ColourBlock.Specs.initialWeight ((N : ℝ) ^ α)) -
      ColourBlock.Specs.discrepancy colour i (ColourBlock.Specs.initialWeight ((N : ℝ) ^ a)) := by
  rw [colourBand_sum colour i N a α hP, poolBand_sum N a α hP]
  simp only [ColourBlock.Specs.discrepancy, sub_div, sub_mul, Finset.sum_sub_distrib]
  ring

theorem largeBand : largeBandStatement := by
  intro k hk α R C H hα hαupper hC hH
  obtain ⟨K, hK, hM⟩ := PrimeEstimates.reciprocalInterval
  let W := (k : ℝ) * (H + 2 * C) + max R 0 + K / Real.log 3 + 1
  let a := α / Real.exp W
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hW : 0 < W := by dsimp [W]; positivity
  have ha : 0 < a := div_pos hα (Real.exp_pos _)
  have haα : a < α := by
    dsimp [a]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr
      (lt_mul_of_one_lt_right hα (Real.one_lt_exp_iff.mpr hW))
  have hlimit : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hlimit.eventually_ge_atTop (3 : ℝ))
  refine ⟨a, ha, haα, max n 3, le_max_right _ _, ?_⟩
  intro N hN D hD hR colour hcolour i
  have hN3 : 3 ≤ N := (le_max_right n 3).trans hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hN1 : (1 : ℝ) ≤ N := by linarith
  let x := (N : ℝ) ^ a
  let z := (N : ℝ) ^ α
  have hx : 3 ≤ x := hn N ((le_max_left n 3).trans hN)
  have hxz : x ≤ z := Real.rpow_le_rpow_of_exponent_le hN1 haα.le
  have hlogx : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hErr : K / Real.log x ≤ K / Real.log 3 :=
    div_le_div_of_nonneg_left hK hlog3 hlogx
  have hRatio : Real.log (Real.log z / Real.log x) = W := by
    have hLN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [show Real.log z = α * Real.log N by
      rw [show z = (N : ℝ) ^ α from rfl, Real.log_rpow (by linarith)],
      show Real.log x = a * Real.log N by
      rw [show x = (N : ℝ) ^ a from rfl, Real.log_rpow (by linarith)]]
    have he : α / a = Real.exp W := by
      dsimp [a]
      field_simp [hα.ne', (Real.exp_pos W).ne']
    rw [mul_div_mul_right _ _ hLN, he, Real.log_exp]
  let U := LocalUniformity.primesUpTo z \ LocalUniformity.primesUpTo x
  have hUn : W - K / Real.log 3 ≤ bandMass U := by
    have hm := (abs_le.mp (hM x z hx hxz)).1
    change -(K / Real.log x) ≤ bandMass U - Real.log (Real.log z / Real.log x) at hm
    rw [hRatio] at hm
    linarith
  have hpU (p : ℕ) : p ∈ U ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ z := by
    change p ∈ LocalUniformity.primesUpTo z \ LocalUniformity.primesUpTo x ↔ _
    rw [Finset.mem_sdiff, LocalUniformity.mem_primesUpTo, LocalUniformity.mem_primesUpTo]
    constructor
    · rintro ⟨⟨hp, hz⟩, hn⟩
      exact ⟨hp, lt_of_not_ge (fun h => hn ⟨hp, h⟩), hz⟩
    · rintro ⟨hp, hx, hz⟩
      exact ⟨⟨hp, hz⟩, fun h => hx.not_ge h.2⟩
  let P := primePool N α D
  have hP : ∀ p ∈ P, (p : ℝ) ≤ z :=
    fun _ hp => (BalancedColour.mem_primePool.mp hp).2.1
  have hremove : primeBand P N a α = U \ D := by
    ext p
    rw [primeBand, Finset.mem_filter, Finset.mem_sdiff, hpU, BalancedColour.mem_primePool]
    tauto
  have hRest : bandMass U ≤ bandMass (primeBand P N a α) + R := by
    rw [hremove]
    calc
      bandMass U = bandMass (U \ D) + bandMass (U ∩ D) := by
        unfold bandMass
        have hdiff : U \ (U ∩ D) = U \ D := by
          ext p
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          tauto
        rw [← hdiff]
        exact (Finset.sum_sdiff Finset.inter_subset_left).symm
      _ ≤ _ := add_le_add_right ((bandMass_mono Finset.inter_subset_right).trans hR) _
  have hd := band_discrepancy colour i N a α hP
  have hlo := (abs_le.mp (hcolour i z (by linarith))).1
  have hhi := (abs_le.mp (hcolour i x (by linarith))).2
  have hp : (k : ℝ) * (H + 2 * C) ≤ bandMass (primeBand P N a α) := by
    have hmax : R ≤ max R 0 := le_max_left _ _
    dsimp [W] at hUn
    linarith
  have hh : H + 2 * C ≤ (1 / (k : ℝ)) * bandMass (primeBand P N a α) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hk']
    simpa [mul_comm] using hp
  linarith


open private colourMass_mul_prime from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment
open private weighted_summable from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencySet

private def weight (Q : Finset ℕ) (m : ℕ) : ℝ := (BinExperimentSpec.colourMass Q m).toReal

private theorem weight_nonneg (Q : Finset ℕ) (m : ℕ) : 0 ≤ weight Q m :=
  ENNReal.toReal_nonneg

private theorem weight_summable {Q : Finset ℕ} (hQ : IsPrimeSet Q) :
    Summable (weight Q) :=
  ENNReal.summable_toReal ((colourMass_tsum Q hQ).trans_ne ENNReal.one_ne_top)

private theorem weight_sum {Q : Finset ℕ} (hQ : IsPrimeSet Q) :
    ∑' m, weight Q m = 1 := by
  have hh := (colourMass_tsum Q hQ).trans_ne ENNReal.one_ne_top
  simp only [weight]
  rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hh), colourMass_tsum Q hQ]
  simp

private theorem weight_zero (Q : Finset ℕ) : weight Q 0 = 0 := by
  simp [weight, BinExperimentSpec.colourMass]

private def mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Finset ℕ) (g : ℕ → V) : V := ∑' m, weight Q m • g m

private theorem mean_summable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Q : Finset ℕ} (hQ : IsPrimeSet Q) {g : ℕ → V} {K : ℝ}
    (hg : ∀ m, ‖g m‖ ≤ K) : Summable (fun m => weight Q m • g m) :=
  weighted_summable ((colourMass_tsum Q hQ).trans_ne ENNReal.one_ne_top) hg

private theorem mean_sum {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (s : Finset ι) (g : ι → ℕ → V) (K : ι → ℝ) (hg : ∀ i ∈ s, ∀ m, ‖g i m‖ ≤ K i) :
    mean Q (fun m => ∑ i ∈ s, g i m) = ∑ i ∈ s, mean Q (g i) := by
  unfold mean
  simp_rw [Finset.smul_sum]
  exact Summable.tsum_finsetSum (fun i hi => mean_summable hQ (hg i hi))

private theorem mean_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : Finset ℕ} (hQ : IsPrimeSet Q) (v : V) : mean Q (fun _ => v) = v := by
  rw [mean, (weight_summable hQ).tsum_smul_const, weight_sum hQ, one_smul]

private theorem mean_on_multiples {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {Q : Finset ℕ} (hQ : IsPrimeSet Q) {p : ℕ} (hp : p ∈ Q)
    (g : ℕ → V) {K : ℝ} (hg : ∀ m, ‖g m‖ ≤ K) :
    mean Q (fun m => if p ∣ m then g m else 0) =
      (1 / (p : ℝ)) • mean Q (fun m => g (p * m)) := by
  have hp0 := (hQ p hp).pos
  have hi : Function.Injective (fun m : ℕ => p * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h
  let F (m : ℕ) := weight Q m • (if p ∣ m then g m else 0)
  have hsupport : Function.support F ⊆ Set.range (fun m : ℕ => p * m) := by
    intro m hm
    by_cases hd : p ∣ m
    · obtain ⟨j, rfl⟩ := hd
      exact ⟨j, rfl⟩
    · exact False.elim (hm (by simp [F, hd]))
  unfold mean
  change (∑' m, F m) = _
  rw [← hi.tsum_eq hsupport, ← (mean_summable hQ (fun m => hg (p * m))).tsum_const_smul]
  apply tsum_congr
  intro m
  simp [F, weight, dvd_mul_right, colourMass_mul_prime Q hQ p hp, ENNReal.toReal_mul,
    ENNReal.toReal_inv, one_div, smul_smul]

private def divides (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem divides_nonneg (p m : ℕ) : 0 ≤ divides p m := by
  by_cases h : p ∣ m <;> simp [divides, h]

private theorem divides_le_one (p m : ℕ) : divides p m ≤ 1 := by
  by_cases h : p ∣ m <;> simp [divides, h]

private theorem divides_norm (p m : ℕ) : ‖divides p m‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (divides_nonneg p m)]
  exact divides_le_one p m

private theorem count_eq_sum (B : Finset ℕ) (m : ℕ) :
    bandCount B m = ∑ p ∈ B, divides p m := by
  unfold bandCount divides
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

private theorem count_nonneg (B : Finset ℕ) (m : ℕ) : 0 ≤ bandCount B m := by
  unfold bandCount
  positivity

private theorem count_le_card (B : Finset ℕ) (m : ℕ) : bandCount B m ≤ B.card := by
  unfold bandCount
  exact_mod_cast Finset.card_filter_le B (· ∣ m)

private theorem mean_divides {Q : Finset ℕ} (hQ : IsPrimeSet Q) {p : ℕ} (hp : p ∈ Q) :
    mean Q (divides p) = 1 / (p : ℝ) := by
  unfold divides
  rw [mean_on_multiples hQ hp (fun _ => (1 : ℝ)) (K := 1) (by simp), mean_const hQ]
  simp

private theorem mean_divides_pair {Q : Finset ℕ} (hQ : IsPrimeSet Q) {p q : ℕ}
    (hp : p ∈ Q) (hq : q ∈ Q) :
    mean Q (fun m => divides p m * divides q m) =
      if p = q then 1 / (p : ℝ) else (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
  have he : (fun m => divides p m * divides q m) =
      fun m => if p ∣ m then divides q m else 0 := by
    funext m
    by_cases h : p ∣ m <;> simp [divides, h]
  rw [he, mean_on_multiples hQ hp (divides q) (divides_norm q)]
  split_ifs with h
  · subst q
    simp only [divides, dvd_mul_right, ite_true]
    rw [mean_const hQ]
    simp
  · have hn : ¬ q ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq (hQ q hq) (hQ p hp)).mp hd).symm
    simp only [show (fun m => divides q (p * m)) = divides q by
      funext m
      simp [divides, (hQ q hq).dvd_mul, hn]]
    rw [mean_divides hQ hq]
    rfl

private theorem mean_count {Q B : Finset ℕ} (hQ : IsPrimeSet Q) (hB : B ⊆ Q) :
    mean Q (bandCount B) = bandMass B := by
  unfold mean at *
  change (∑' m, weight Q m • bandCount B m) = _
  simp_rw [count_eq_sum]
  change mean Q (fun m => ∑ p ∈ B, divides p m) = _
  rw [mean_sum hQ B divides (fun _ => 1) (fun p _ => divides_norm p)]
  exact Finset.sum_congr rfl (fun p hp => mean_divides hQ (hB hp))

private theorem mean_count_sq_le {Q B : Finset ℕ} (hQ : IsPrimeSet Q) (hB : B ⊆ Q) :
    mean Q (fun m => bandCount B m ^ 2) ≤ bandMass B + bandMass B ^ 2 := by
  have he (m : ℕ) : bandCount B m ^ 2 =
      ∑ p ∈ B, ∑ q ∈ B, divides p m * divides q m := by
    rw [count_eq_sum, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hb (p q m : ℕ) : ‖divides p m * divides q m‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (divides_norm q m)).trans (divides_norm p m)
  have hs (p m : ℕ) : ‖∑ q ∈ B, divides p m * divides q m‖ ≤ (B.card : ℝ) := by
    calc
      _ ≤ ∑ q ∈ B, ‖divides p m * divides q m‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ B, (1 : ℝ) := Finset.sum_le_sum (fun q _ => hb p q m)
      _ = _ := by simp
  simp_rw [he]
  rw [mean_sum hQ B _ (fun _ => B.card) (fun p _ => hs p)]
  have hdouble : bandMass B ^ 2 =
      ∑ p ∈ B, ∑ q ∈ B, (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
    rw [bandMass, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hdouble, bandMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [mean_sum hQ B _ (fun _ => 1) (fun q _ => hb p q)]
  have hdiag : (∑ q ∈ B, if q = p then 1 / (p : ℝ) else 0) = 1 / (p : ℝ) := by
    rw [Finset.sum_ite_eq', ite_eq_left hp]
  calc
    _ ≤ ∑ q ∈ B, ((if q = p then 1 / (p : ℝ) else 0) +
        (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [mean_divides_pair hQ (hB hp) (hB hq)]
      by_cases h : p = q
      · subst q
        simp
        positivity
      · simp [h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib, hdiag]

theorem countMoments : countMomentsStatement := by
  intro Q B hQ hB
  change mean Q (bandCount B) = bandMass B ∧
    mean Q (fun m => (bandCount B m - bandMass B) ^ 2) ≤ bandMass B
  refine ⟨mean_count hQ hB, ?_⟩
  let L := bandMass B
  have hL : 0 ≤ L := bandMass_nonneg _
  have hs : Summable (fun m => weight Q m * bandCount B m) :=
    mean_summable hQ (K := B.card) (fun m => by
      rw [Real.norm_of_nonneg (count_nonneg _ _)]
      exact count_le_card _ _)
  have hs₂ : Summable (fun m => weight Q m * bandCount B m ^ 2) :=
    mean_summable hQ (K := (B.card : ℝ)^2) (fun m => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (count_nonneg _ _) (count_le_card _ _) _)
  change (∑' m, weight Q m * (bandCount B m - L) ^ 2) ≤ L
  have he (m : ℕ) : weight Q m * (bandCount B m - L) ^ 2 =
      (weight Q m * bandCount B m ^ 2 - (2 * L) * (weight Q m * bandCount B m)) +
        weight Q m * L ^ 2 := by ring
  simp_rw [he]
  rw [((hs₂.sub (hs.mul_left _)).tsum_add ((weight_summable hQ).mul_right _)),
    hs₂.tsum_sub (hs.mul_left _), tsum_mul_left, tsum_mul_right, weight_sum hQ, one_mul]
  change mean Q (fun m => bandCount B m ^ 2) - (2 * L) * mean Q (bandCount B) + L ^ 2 ≤ L
  have h₂ := mean_count_sq_le hQ hB
  rw [mean_count hQ hB]
  change mean Q (fun m => bandCount B m ^ 2) ≤ L + L ^ 2 at h₂
  change mean Q (fun m => bandCount B m ^ 2) - 2 * L * L + L ^ 2 ≤ L
  linarith


private def expI (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem expI_norm (x : ℝ) : ‖expI x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

private theorem expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by
  simp [expI, add_mul, Complex.exp_add]

theorem insertionError : insertionErrorStatement := by
  intro Q B hQ hB hL Y t f hf
  let L := bandMass B
  let g (m : ℕ) := expI (t * Y m) * f (Real.log m)
  let b (m : ℕ) := bandCount B m - L
  have hg (m : ℕ) : ‖g m‖ ≤ 1 := by simpa [g, norm_mul, expI_norm] using hf (Real.log m)
  have hc (m : ℕ) : 0 ≤ bandCount B m := count_nonneg _ _
  have hb (m : ℕ) : |b m| ≤ (B.card : ℝ) + L := by
    apply abs_le.mpr
    have := count_le_card B m
    have := hc m
    have : (0 : ℝ) ≤ B.card := by positivity
    dsimp [b]
    constructor <;> linarith
  have sb : Summable (fun m => weight Q m * |b m|) :=
    mean_summable hQ (fun m => by simpa [Real.norm_eq_abs] using hb m)
  have sb₂ : Summable (fun m => weight Q m * b m ^ 2) :=
    mean_summable hQ (K := ((B.card : ℝ) + L)^2) (fun m => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb m) _)
  have hs := Real.sqrt_pos.mpr hL
  have hsv : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hvariance : ∑' m, weight Q m * b m ^ 2 ≤ L := (countMoments Q B hQ hB).2
  have hdev : ∑' m, weight Q m * |b m| ≤ Real.sqrt L := by
    have hpoint (m : ℕ) :
        (2 * Real.sqrt L) * (weight Q m * |b m|) ≤ weight Q m * b m^2 + weight Q m * L := by
      have ha : |b m| ^ 2 = b m ^ 2 := sq_abs _
      have ht : (2 * Real.sqrt L) * |b m| ≤ b m ^ 2 + L := by
        nlinarith [sq_nonneg (|b m| - Real.sqrt L)]
      have hh := mul_le_mul_of_nonneg_left ht (weight_nonneg Q m)
      linarith only [hh]
    have hh := (sb.mul_left (2 * Real.sqrt L)).tsum_le_tsum hpoint
      (sb₂.add ((weight_summable hQ).mul_right L))
    rw [tsum_mul_left, sb₂.tsum_add ((weight_summable hQ).mul_right L),
      tsum_mul_right, weight_sum hQ, one_mul] at hh
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * Real.sqrt L)).mp
    nlinarith
  let F (m : ℕ) := weight Q m • (b m • g m)
  have hdom (m : ℕ) : ‖F m‖ ≤ weight Q m * |b m| := by
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _ _), norm_smul, Real.norm_eq_abs,
      ← mul_assoc]
    simpa using mul_le_mul_of_nonneg_left (hg m) (mul_nonneg (weight_nonneg Q m) (abs_nonneg _))
  have hnorm := sb.of_nonneg_of_le (fun m => norm_nonneg (F m)) hdom
  have hF : ‖∑' m, F m‖ ≤ Real.sqrt L :=
    (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hdom sb).trans hdev)
  have hcount : Summable (fun m => (weight Q m * bandCount B m) • g m) := by
    simpa only [smul_smul] using
      (mean_summable hQ (g := fun m => bandCount B m • g m) (K := B.card) (fun m => by
        rw [norm_smul, Real.norm_of_nonneg (hc m)]
        exact (mul_le_of_le_one_right (hc m) (hg m)).trans (count_le_card B m)))
  have hsg := mean_summable hQ hg
  have he : L⁻¹ • insertedMean Q B Y t f - logTestMean Q Y t f = L⁻¹ • ∑' m, F m := by
    change L⁻¹ • (∑' m, (weight Q m * bandCount B m) • g m) -
      (∑' m, weight Q m • g m) = _
    have hpoint (m : ℕ) : F m =
        (weight Q m * bandCount B m) • g m - L • (weight Q m • g m) := by
      dsimp only [F, b]
      rw [sub_smul, smul_sub, smul_smul, smul_smul, mul_comm (weight Q m) L, ← smul_smul L (weight Q m)]
    simp_rw [hpoint]
    rw [hcount.tsum_sub (hsg.const_smul L), hsg.tsum_const_smul,
      smul_sub, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  calc
    _ ≤ L⁻¹ * Real.sqrt L := mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hL.le)
    _ = (Real.sqrt L)⁻¹ := by
      rw [← one_div (Real.sqrt L), eq_div_iff hs.ne', mul_assoc, ← pow_two, hsv, inv_mul_cancel₀ hL.ne']


open private weighted_tsum_norm_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencySet

private theorem integrable_fourier_mean {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (A X : ℕ → ℝ) {f : ℝ → ℂ} (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    Integrable (fun v : ℝ => RealFourier.transform f v *
      mean Q (fun m => expI (A m - v * X m))) := by
  have hf' := RealFourier.integrable_transform f hs hf
  have hc (m : ℕ) : Continuous (fun v : ℝ => weight Q m • expI (A m - v * X m)) := by
    unfold expI
    fun_prop
  have hm : AEMeasurable (fun v : ℝ => mean Q (fun m => expI (A m - v * X m))) volume :=
    AEMeasurable.tsum (fun m => (hc m).measurable.aemeasurable)
  refine hf'.norm.mono' (hf'.1.mul hm.aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact weighted_tsum_norm_le (colourMass_tsum Q hQ) (fun m => (expI_norm _).le)

private theorem fourier_mean {Q : Finset ℕ} (hQ : IsPrimeSet Q) (A X : ℕ → ℝ)
    {f : ℝ → ℂ} (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ v : ℝ, RealFourier.transform f v *
      mean Q (fun m => expI (A m - v * X m))) =
    mean Q (fun m => expI (A m) * f (X m)) := by
  let F (m : ℕ) (v : ℝ) := weight Q m • (RealFourier.transform f v * expI (A m - v * X m))
  have hf' := RealFourier.integrable_transform f hs hf
  have hFn (m : ℕ) (v : ℝ) : ‖F m v‖ = weight Q m * ‖RealFourier.transform f v‖ := by
    simp [F, Real.norm_of_nonneg (weight_nonneg Q m), expI_norm]
  have hFi (m : ℕ) : Integrable (F m) := by
    have hcont : Continuous (fun v : ℝ => expI (A m - v * X m)) := by
      unfold expI
      fun_prop
    have hm : AEStronglyMeasurable (weight Q m •
        (RealFourier.transform f * fun v : ℝ => expI (A m - v * X m))) volume :=
      (hf'.1.mul hcont.aestronglyMeasurable).const_smul (weight Q m)
    exact (hf'.norm.const_mul (weight Q m)).mono' hm (ae_of_all _ fun v => (hFn m v).le)
  have hFs : Summable (fun m => ∫ v : ℝ, ‖F m v‖) := by
    simp_rw [hFn, integral_const_mul]
    exact (weight_summable hQ).mul_right _
  have hpoint (v : ℝ) : RealFourier.transform f v *
      mean Q (fun m => expI (A m - v * X m)) = ∑' m, F m v := by
    simp only [mean, F, Complex.real_smul]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    ring
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs, ← tsum_mul_left]
  unfold mean
  apply tsum_congr
  intro m
  have hphase (v : ℝ) :
      expI (A m - v * X m) = expI (A m) *
        Complex.exp (-(Complex.I * v * X m)) := by
    rw [sub_eq_add_neg, expI_add]
    congr 1
    unfold expI
    congr 1
    push_cast
    ring
  have hi : (∫ v : ℝ, F m v) = (weight Q m : ℂ) * expI (A m) *
      ∫ v : ℝ, RealFourier.transform f v * Complex.exp (-(Complex.I * v * X m)) := by
    simp_rw [F, hphase, Complex.real_smul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by ring
  change _ = weight Q m • (expI (A m) * f (X m))
  rw [hi, RealFourier.inversion f hs hf (X m), Complex.real_smul]
  ring

private theorem scaled_mul_prime {P : Finset ℕ} {p m d : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (hm : m ≠ 0)
    (labels : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    scaledContribution P labels u η (p * m) =
      scaledContribution P labels u η m + ⟪u, labels p⟫_ℝ / η := by
  unfold scaledContribution BinExperimentSpec.primeContribution CoreSpec.primeExponent
  rw [Nat.factorization_mul hp.ne_zero hm]
  simp only [Finsupp.add_apply, add_nsmul, Finset.sum_add_distrib, inner_add_right, add_div]
  rw [add_comm]
  congr 1
  rw [hp.factorization]
  have he (q : ℕ) : (Finsupp.single p (1 : ℕ) q) • labels q =
      if q = p then labels p else 0 := by
    by_cases h : q = p
    · subst q
      simp
    · simp [Finsupp.single_eq_of_ne h, h]
  simp_rw [he, Finset.sum_ite_eq', ite_eq_left hpP]

private theorem shifted_inserted_mean {P Q B : Finset ℕ} (hP : IsPrimeSet P)
    (hQ : Q ⊆ P) (hB : B ⊆ Q) {d : ℕ}
    (labels : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (η t : ℝ) (f : ℝ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
    let Y := scaledContribution P labels u η
    insertedMean Q B Y t f =
      ∑ p ∈ B, (1 / (p : ℝ)) •
        mean Q (fun m => expI (t * (Y m + y p)) * f (Real.log m + Real.log p)) := by
  dsimp only
  let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
  let Y := scaledContribution P labels u η
  let g (m : ℕ) := expI (t * Y m) * f (Real.log m)
  have hg (m : ℕ) : ‖g m‖ ≤ 1 := by simpa [g, norm_mul, expI_norm] using hf (Real.log m)
  have hQp : IsPrimeSet Q := fun p hp => hP p (hQ hp)
  change (∑' m, (weight Q m * bandCount B m) • g m) = _
  simp_rw [← smul_smul, count_eq_sum, Finset.sum_smul]
  change mean Q (fun m => ∑ p ∈ B, divides p m • g m) = _
  have htest (p m : ℕ) : divides p m • g m = if p ∣ m then g m else 0 := by
    by_cases hd : p ∣ m <;> simp [divides, hd]
  simp_rw [htest]
  rw [mean_sum hQp B _ (fun _ => 1) (fun p _ m => by
    by_cases hd : p ∣ m <;> simp [hd, hg m])]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mean_on_multiples hQp (hB hp) g hg]
  congr 1
  unfold mean
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · simp [hm, weight_zero]
  have hp' := hQp p (hB hp)
  have hY := scaled_mul_prime hp' (hQ (hB hp)) hm labels u η
  change weight Q m • g (p * m) =
    weight Q m • (expI (t * (Y m + y p)) * f (Real.log m + Real.log p))
  unfold g
  rw [show Y (p * m) = Y m + y p from hY, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp'.ne_zero) (by exact_mod_cast hm), add_comm (Real.log p)]

theorem fourierIdentity : fourierIdentityStatement := by
  intro P Q B hP hQ hB d labels u η t f hs hf hfb
  dsimp only
  rw [shifted_inserted_mean hP hQ hB labels u η t f hfb]
  dsimp only
  let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
  let Y := scaledContribution P labels u η
  let A (p m : ℕ) := t * (Y m + y p)
  let X (p m : ℕ) := Real.log m + Real.log p
  have hQp : IsPrimeSet Q := fun p hp => hP p (hQ hp)
  have hpoint (v : ℝ) : RealFourier.transform f v * bandPolynomial B y t v *
      jointCharacteristic Q Y t v =
      ∑ p ∈ B, (1 / (p : ℝ)) • (RealFourier.transform f v *
        mean Q (fun m => expI (A p m - v * X p m))) := by
    simp only [bandPolynomial, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [jointCharacteristic, mean, Complex.real_smul]
    simp only [← tsum_mul_left]
    apply tsum_congr
    intro m
    have he : expI (A p m - v * X p m) =
        expI (t * y p - v * Real.log p) * expI (t * Y m - v * Real.log m) := by
      rw [← expI_add]
      congr 1
      dsimp [A, X]
      ring
    rw [he]
    change RealFourier.transform f v * ((↑(1 / (p : ℝ)) : ℂ) * expI _) *
        ((weight Q m : ℂ) * expI _) = _
    ring
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ v : ℝ,
    RealFourier.transform f v * bandPolynomial B y t v * jointCharacteristic Q Y t v) =
      ∑ p ∈ B, (1 / (p : ℝ)) • mean Q (fun m => expI (A p m) * f (X p m))
  simp_rw [hpoint]
  let G (p : ℕ) (v : ℝ) := (1 / (p : ℝ)) • (RealFourier.transform f v *
    mean Q (fun m => expI (A p m - v * X p m)))
  have hG (p : ℕ) : Integrable (G p) :=
    (integrable_fourier_mean hQp (A p) (X p) hs hf).smul (1 / (p : ℝ))
  change _ * (∫ v : ℝ, ∑ p ∈ B, G p v) = _
  rw [integral_finsetSum B (f := G) (fun p _ => hG p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he (v : ℝ) : G p v = (1 / (p : ℝ)) • (RealFourier.transform f v *
    mean Q (fun m => expI (A p m - v * X p m))) := rfl
  simp_rw [he]
  rw [integral_smul, Complex.real_smul, Complex.real_smul, ← fourier_mean hQp (A p) (X p) hs hf]
  ring

theorem detection : detectionStatement := by
  intro P Q B hP hQ hB ε hε hmass d labels u η E f hdata t ht
  obtain ⟨hs, hf, hfb, hcor⟩ := hdata t ht
  let L := bandMass B
  have hpos : 0 < L := lt_of_lt_of_le (by positivity : 0 < (2 / ε) ^ 2) hmass
  have hroot : 2 / ε ≤ Real.sqrt L :=
    (Real.le_sqrt (by positivity) hpos.le).2 hmass
  have herr : (Real.sqrt L)⁻¹ ≤ ε / 2 := by
    have hi := inv_anti₀ (by positivity : 0 < 2 / ε) hroot
    simpa [inv_div] using hi
  let Y := scaledContribution P labels u η
  have hi := (insertionError Q B (fun p hp => hP p (hQ hp)) hB hpos Y t (f t) hfb).trans herr
  have htri := norm_sub_norm_le (logTestMean Q Y t (f t)) (L⁻¹ • insertedMean Q B Y t (f t))
  rw [norm_sub_rev] at htri
  have hlow : ε / 2 ≤ ‖L⁻¹ • insertedMean Q B Y t (f t)‖ := by linarith
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_eq_div] at hlow
  rw [fourierIdentity P Q B hP hQ hB d labels u η t (f t) hs hf hfb]
  exact (le_div_iff₀ hpos).mp hlow


/-- Apply band detection with the tests furnished by the same-bin experiment. -/
theorem detectOnBalancedColour :
    ∃ c : ℝ, 0 < c ∧ ∀ (w : ℝ → ℝ), BinExperimentSpec.IsBinWindow w →
      ∀ (δ : ℝ), 0 < δ → ∀ (k : ℕ), 0 < k →
      ∀ (α R C : ℝ), 0 < α → α < 1 / 4 → 0 ≤ C →
      ∃ K a : ℝ, 0 < K ∧ 0 < a ∧ a < α ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N → ∀ (D : Finset ℕ),
        (∀ p ∈ D, p.Prime ∧ p ≤ N) → bandMass D ≤ R →
        ∀ (colour : primePool N α D → Fin k),
        (∀ (i : Fin k) (x : ℝ), 1 ≤ x →
          |ColourBlock.Specs.discrepancy colour i (ColourBlock.Specs.initialWeight x)| ≤ C) →
        ∀ (i : Fin k) (d : ℕ) (labels : ℕ → EuclideanSpace ℝ (Fin d))
          (u : EuclideanSpace ℝ (Fin d)) (η : ℝ), 0 < η →
        let P := primePool N α D
        let Q := colourPrimes colour i
        let B := primeBand Q N a α
        let Y := scaledContribution P labels u η
        let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
        ENNReal.ofReal δ ≤ smallBall Q w Y →
          (2 / (c * δ)) ^ 2 ≤ bandMass B ∧
          ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (-1) 1 ∧
            ENNReal.ofReal (c * δ) ≤ volume E ∧
            ∀ t ∈ E, c * δ ≤ phaseEnergy Q w Y t ∧
              ∃ f : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
                HasCompactSupport f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
                c * δ ≤ ‖logTestMean Q Y t f‖ ∧
                l2Norm f + l2Norm (deriv f) ≤ K * Real.sqrt (Real.log N) ∧
                ((c * δ) / 2) * bandMass B ≤ ‖bandIntegral Q B y Y t f‖ := by
  obtain ⟨c, hc, hFreq⟩ := frequencySet
  refine ⟨c, hc, ?_⟩
  intro w hw δ hδ k hk α R C hα hαupper hC
  obtain ⟨K, hK, hFreq⟩ := hFreq w hw δ hδ
  have hεδ : 0 < c * δ := mul_pos hc hδ
  obtain ⟨a, ha, haα, N₀, hN₀, hband⟩ :=
    largeBand k hk α R C ((2 / (c * δ)) ^ 2) hα hαupper hC (by positivity)
  refine ⟨K, a, hK, ha, haα, N₀, hN₀, ?_⟩
  intro N hN D hD hR colour hbal i d labels u η hη P Q B Y y hsmall
  have hmass : (2 / (c * δ)) ^ 2 ≤ bandMass B := hband N hN D hD hR colour hbal i
  have hP : IsPrimeSet P := fun p hp => (BalancedColour.mem_primePool.mp hp).1
  have hQ : Q ⊆ P := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have hB : B ⊆ Q := Finset.filter_subset _ _
  have hQN (p : ℕ) (hp : p ∈ Q) : p ≤ N := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hα1 : α ≤ 1 := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le hN1 hα1
    rw [Real.rpow_one] at hpow
    exact_mod_cast ((BalancedColour.mem_primePool.mp (hQ hp)).2.1.trans hpow)
  obtain ⟨E, hE, hEt, hvol, htests⟩ :=
    hFreq N P Q (hN₀.trans hN) hP hQ hQN d labels u η hη hsmall
  refine ⟨hmass, E, hE, hEt, hvol, ?_⟩
  intro t ht
  obtain ⟨henergy, f, hf, hs, hfb, hcor, hsize⟩ := htests t ht
  refine ⟨henergy, f, hf, hs, hfb, hcor, hsize, ?_⟩
  exact detection P Q B hP hQ hB (c * δ) hεδ hmass d labels u η {t} (fun _ => f)
    (fun s hst => (Set.mem_singleton_iff.mp hst).symm ▸
      ⟨hs, hf.of_le (by norm_num), hfb, hcor⟩) t (Set.mem_singleton t)

end
end ArithmeticShiftLaws.BandDetection
