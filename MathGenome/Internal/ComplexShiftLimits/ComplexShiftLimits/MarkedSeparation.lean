import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallFourier
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MarkedSeparation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology BoundedContinuousFunction

namespace ComplexShiftLimits.MarkedSeparation

open MarkedSeparationSpec MarkedLargeSpec NoiseDataSpec SmallPrimeMomentsSpec
open PrimeSimplexSpec
open ShiftLimits.BinIntensitySpec (piece pieceDensity largePrimes)
open NoiseSpec (fourierMoment)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open private norm_character continuous_character finiteFourierExpansion uniformPrefix_integral primeSet_card
  primeOrder_pointwise primeExpansion centredIntegral finite_ambientStrip ambientStrip_fst
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private mem_largePrimes tuple_piece_sum tuple_prod_dvd_iff tuple_prod_pos floorWeight_bounds
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
open private smallPrimes_prime from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPrimeMoments

private theorem character_add (b : ℤ) (x y : ℝ) :
    character b (x + y) = character b x * character b y := by
  simp [character, mul_add, Complex.exp_add]

private theorem sum_prefix_succ {E : Type*} [AddCommMonoid E] (M : ℕ) (F : ℕ → E) :
    (∑ n ∈ Finset.Icc 1 M, F n) = ∑ n ∈ Finset.range M, F (n + 1) := by
  apply Finset.sum_bij (fun n _ => n - 1)
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    omega
  · intro n hn
    refine ⟨n + 1, ?_, by omega⟩
    simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  · intro n hn
    have h := (Finset.mem_Icc.mp hn).1
    rw [Nat.sub_add_cancel h]

private theorem empirical_eq_integral (N M : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (d : ℝ) (b : ℤ) :
    SmallFourierSpec.empiricalFourier N M g d b =
      ∫ n, character b (primeSmallAngleSum N g d n)
        ∂(ShiftSpec.uniformPrefix M : Measure ℕ) := by
  rw [uniformPrefix_integral, sum_prefix_succ]
  rfl

private theorem sum_prefix_multiples {E : Type*} [AddCommMonoid E] {Q : ℕ}
    (hQ : 0 < Q) (N : ℕ) (F : ℕ → E) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Q ∣ n), F n) =
      ∑ m ∈ Finset.Icc 1 (N / Q), F (Q * m) := by
  symm
  apply Finset.sum_bij (fun m _ => Q * m)
  · intro m hm
    obtain ⟨hm, hmN⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hQ hm, by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hQ).mp hmN⟩,
      dvd_mul_right _ _⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hQ h
  · intro n hn
    obtain ⟨hn, m, rfl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hm, hmN⟩ := Finset.mem_Icc.mp hn
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · cases m with
      | zero => simp at hm
      | succ m => exact Nat.succ_pos _
    · apply (Nat.le_div_iff_mul_le hQ).mpr
      simpa [Nat.mul_comm] using hmN
  · intro m hm
    rfl

private theorem smallPrimeSum_mul {ε d : ℝ} (hd : d ≤ ε)
    {N : ShiftSpec.Positive} (g : ShiftSpec.Phase) {k : ℕ}
    (q : Fin k → ↥(largePrimes ε N)) (m : ℕ) :
    primeSmallAngleSum N g d ((∏ i, (q i : ℕ)) * m) =
      primeSmallAngleSum N g d m := by
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := smallPrimes_prime hp
  have hp' : primePartSize (N : ℕ) p ≤ d := (Finset.mem_filter.mp hp).2
  have hn : ¬ p ∣ ∏ i, (q i : ℕ) := by
    intro h
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hprime) _).mp h
    have hlarge := mem_largePrimes.mp (q i).property
    have heq := (Nat.prime_dvd_prime_iff_eq hprime hlarge.2.1).mp hi
    exact (not_lt_of_ge (hp'.trans hd)) (by
      rw [heq]
      exact hlarge.2.2)
  have hiff : p ∣ (∏ i, (q i : ℕ)) * m ↔ p ∣ m := by
    rw [hprime.dvd_mul, or_iff_right hn]
  simp only [hiff]

private theorem quotient_interior {N Q : ℕ} (hN : 1 < N) (hQ : 0 < Q)
    {α : ℝ} (_hα : 0 < α) (hbig : (2 : ℝ) ≤ (N : ℝ) ^ (α / 2))
    (hinterior : piece N Q ≤ 1 - α) :
    (N : ℝ) ^ (α / 2) ≤ ((N / Q : ℕ) : ℝ) := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans hNr
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlog : Real.log (Q : ℝ) ≤ (1 - α) * Real.log (N : ℝ) :=
    (div_le_iff₀ (Real.log_pos hNr)).mp hinterior
  have hqpow : (Q : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    calc
      (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log hQr).symm
      _ ≤ Real.exp ((1 - α) * Real.log N) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.rpow_def_of_pos hNpos, mul_comm]
  have hquot : (N : ℝ) ^ α ≤ (N : ℝ) / Q := by
    apply (le_div_iff₀ hQr).mpr
    calc
      _ ≤ (N : ℝ) ^ α * (N : ℝ) ^ (1 - α) :=
        mul_le_mul_of_nonneg_left hqpow (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; ring_nf; simp
  have hf := (floorWeight_bounds (N := N) hN.le hQ).1
  have hf' := (le_div_iff₀ hNpos).mp hf
  have hmul : ((Q : ℝ)⁻¹ - (N : ℝ)⁻¹) * N = (N : ℝ) / Q - 1 := by
    field_simp
  rw [hmul] at hf'
  have hs : (N : ℝ) ^ α = ((N : ℝ) ^ (α / 2)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hs] at hquot
  nlinarith

private theorem norm_fourierMoment_le_one (J : ProbabilityMeasure Circle) (b : ℤ) :
    ‖fourierMoment J b‖ ≤ 1 := by
  change ‖∫ z : Circle, (z : ℂ) ^ b ∂(J : Measure Circle)‖ ≤ 1
  simpa using (norm_integral_le_of_norm_le_const (μ := (J : Measure Circle))
    (C := 1) (f := fun u => ((u ^ b : Circle) : ℂ))
    (ae_of_all _ fun u => (Circle.norm_coe (u ^ b)).le))


private def tupleWeight {ε : ℝ} {N k : ℕ} (q : Fin k → ↥(largePrimes ε N)) : ℝ :=
  if Function.Injective q then ((N / ∏ i, (q i : ℕ) : ℕ) : ℝ) / N else 0

private def tupleMarks {ε : ℝ} {N k : ℕ} (g : ShiftSpec.Phase)
    (q : Fin k → ↥(largePrimes ε N)) : Fin k → ℝ × Angle :=
  fun i => (piece N (q i), principalAngle (g (q i)))

private def conditionalPrimeTest {ε : ℝ} {N : ShiftSpec.Positive} (g : ShiftSpec.Phase)
    (d : ℝ) (b : ℤ) {k : ℕ} (q : Fin k → ↥(largePrimes ε N)) : ℂ :=
  if h : 0 < (N : ℕ) / ∏ i, (q i : ℕ) then
    SmallFourierSpec.empiricalFourier N ⟨_, h⟩ g d b else 0

private theorem norm_conditionalPrimeTest {ε : ℝ} {N : ShiftSpec.Positive} (g : ShiftSpec.Phase)
    (d : ℝ) (b : ℤ) {k : ℕ} (q : Fin k → ↥(largePrimes ε N)) :
    ‖conditionalPrimeTest g d b q‖ ≤ 1 := by
  unfold conditionalPrimeTest
  split
  · rename_i h
    let M : ShiftSpec.Positive := ⟨_, h⟩
    change ‖SmallFourierSpec.empiricalFourier N M g d b‖ ≤ 1
    rw [empirical_eq_integral]
    simpa using (norm_integral_le_of_norm_le_const (μ := (ShiftSpec.uniformPrefix M : Measure ℕ))
      (C := 1) (f := fun n => character b (primeSmallAngleSum N g d n))
      (ae_of_all _ fun n => (norm_character b _).le))
  · simp

private def primeError (N : ShiftSpec.Positive) (ε : ℝ) (g : ShiftSpec.Phase)
    (d : ℝ) (b : ℤ) (c : ℂ) (k : ℕ) : ℂ :=
  ∑ q : Fin k → ↥(largePrimes ε N),
    (tupleWeight q : ℂ) * selectionTest b (tupleMarks g q) *
      (conditionalPrimeTest g d b q - c)

/-- On each ordered divisor selection, the remaining integer is sampled on a shorter prefix. -/
private theorem primeError_expansion {N : ShiftSpec.Positive} (hN : 1 < (N : ℕ))
    {ε d : ℝ} (hε : 0 < ε) (hd : d ≤ ε) (g : ShiftSpec.Phase) (b : ℤ) (c : ℂ) :
    (∫ n, (character b (primeSmallAngleSum N g d n) - c) *
      character b (primeLargeAngleSum ε N g n) ∂(ShiftSpec.uniformPrefix N : Measure ℕ)) =
      ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1), primeError N ε g d b c k / (k.factorial : ℂ) := by
  classical
  let f (n : ℕ) := character b (primeSmallAngleSum N g d n) - c
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 (N : ℕ)) :
      character b (primeLargeAngleSum ε N g n) =
        ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1),
          (∑ q : Fin k → ↥(largePrimes ε N),
            if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then
              selectionTest b (tupleMarks g q) else 0) / (k.factorial : ℂ) := by
    have hpos := (Finset.mem_Icc.mp hn).1
    have hle := (Finset.mem_Icc.mp hn).2
    rw [primeLargeAngleSum, finiteFourierExpansion _ _ _ _ (primeSet_card ε hε hN hpos hle)]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun w : ℂ => w / (k.factorial : ℂ))
      (primeOrder_pointwise ε N n hpos hle (fun p => principalAngle (g p)) b k).symm
  rw [uniformPrefix_integral]
  change (∑ n ∈ Finset.Icc 1 (N : ℕ), f n * _) / _ = _
  rw [Finset.sum_congr rfl (fun n hn => congrArg (f n * ·) (hpoint n hn))]
  simp only [Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_div, div_div, mul_comm _ ((N : ℕ) : ℂ), ← div_div]
  apply congrArg (fun w : ℂ => w / (k.factorial : ℂ))
  rw [Finset.sum_comm, Finset.sum_div, primeError]
  apply Finset.sum_congr rfl
  intro q hq
  let Q := ∏ i, (q i : ℕ)
  let T := selectionTest b (tupleMarks g q)
  have hQ : 0 < Q := tuple_prod_pos q
  by_cases hi : Function.Injective q
  · have heq (n : ℕ) :
        f n * (if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then T else 0) =
          if Q ∣ n then f n * T else 0 := by
      simp only [hi, true_and, ← tuple_prod_dvd_iff q hi]
      split_ifs <;> simp
    change (∑ n ∈ Finset.Icc 1 (N : ℕ), f n *
      (if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then T else 0)) / _ =
        (tupleWeight q : ℂ) * T * _
    rw [Finset.sum_congr rfl (fun n (_ : n ∈ Finset.Icc 1 (N : ℕ)) => heq n),
      ← Finset.sum_filter, sum_prefix_multiples hQ]
    simp only [tupleWeight, hi, ite_true]
    by_cases hm : 0 < (N : ℕ) / Q
    · let M : ShiftSpec.Positive := ⟨(N : ℕ) / Q, hm⟩
      have hsum :
          (∑ m ∈ Finset.Icc 1 (M : ℕ), f (Q * m) * T) =
            ((∑ m ∈ Finset.Icc 1 (M : ℕ), character b (primeSmallAngleSum N g d m)) -
              (M : ℕ) * c) * T := by
        rw [← Finset.sum_mul, Finset.sum_congr rfl (fun m _ =>
          show f (Q * m) = f m by simp only [f, Q, smallPrimeSum_mul hd g q])]
        simp [f, Finset.sum_sub_distrib, Nat.card_Icc, nsmul_eq_mul]
      have hM : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hNc : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.property.ne'
      change (∑ m ∈ Finset.Icc 1 (M : ℕ), f (Q * m) * T) / _ = _
      have hcond : conditionalPrimeTest g d b q = SmallFourierSpec.empiricalFourier N M g d b :=
        dite_eq_left hm
      rw [hsum, hcond, empirical_eq_integral, uniformPrefix_integral]
      push_cast
      change _ / ((N : ℕ) : ℂ) = (((M : ℕ) : ℂ) / ((N : ℕ) : ℂ)) * T * _
      field_simp
    · have hm0 : (N : ℕ) / Q = 0 := Nat.eq_zero_of_not_pos hm
      change (∑ m ∈ Finset.Icc 1 (N.val / Q), f (Q * m) * T) / _ =
        ((↑(N.val / Q) / (N.val : ℝ) : ℝ) : ℂ) * T * _
      rw [hm0]
      simp
  · simp [hi, tupleWeight]

private theorem tupleWeight_nonneg {ε : ℝ} {N k : ℕ}
    (q : Fin k → ↥(largePrimes ε N)) : 0 ≤ tupleWeight q := by
  unfold tupleWeight
  split_ifs <;> positivity

private theorem tupleWeight_sum (ε : ℝ) (N : ShiftSpec.Positive) (k : ℕ)
    (g : ShiftSpec.Phase) (A : Set (Fin k → ℝ × Angle)) (hA : MeasurableSet A) :
    ∑ q : Fin k → ↥(largePrimes ε N),
      A.indicator (fun _ => tupleWeight q) (tupleMarks g q) =
      (markedDivisorWeights ε N k (fun p => principalAngle (g p)) A).toReal := by
  classical
  rw [markedDivisorWeights, Measure.finsetSum_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro q _
    by_cases hi : Function.Injective q
    · simp only [hi, ite_true, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      change A.indicator (fun _ => tupleWeight q) (tupleMarks g q) =
        (_ * A.indicator (fun _ => (1 : ℝ≥0∞)) (tupleMarks g q)).toReal
      by_cases hq : tupleMarks g q ∈ A
      · simp only [indicator_of_mem hq, mul_one, tupleWeight, hi, ite_true, ENNReal.toReal_div,
          ENNReal.toReal_natCast]
      · simp only [indicator_of_notMem hq, mul_zero, ENNReal.toReal_zero]
    · simp [hi, tupleWeight]
  · intro q _
    split_ifs
    · rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      apply ENNReal.mul_ne_top
      · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast N.property.ne')
      · by_cases hx : (fun i => (piece N (q i), principalAngle (g (q i)))) ∈ A <;>
          simp [hx]
    · simp

open private norm_selectionTest primeAmbientStrip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private markedDivisor_finite boundaryStrip_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex

/-- Interior tuples use uniform convergence on shorter prefixes, while the top strip contributes vanishing mass. -/
private theorem primeOrderError_tendsto (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase) (d : ℕ → ℝ)
    (B : JumpMeasure) (J : ProbabilityMeasure Circle)
    (ν : Measure (ℝ × Angle)) [IsFiniteMeasure ν]
    (hN : Tendsto N atTop atTop) (hNat : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hp : ∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1))
    (hE : ∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C)
    (hanti : Antitone d) (hpos : ∀ j, 0 < d j) (hd : Tendsto d atTop (𝓝 0))
    (hB : Tendsto (fun j => smallPrimeEnergy (N j) (g j) (d j)) atTop (𝓝 B))
    (hJ : IsJumpLaw B J)
    (hw : ShiftLimits.BinIntensitySpec.WeakLimit
      (fun j => markedPrimeMeasure ε (N j) (fun p => principalAngle (g j p))) ν)
    (hν : ν.map Prod.fst = pieceDensity ε) (b : ℤ) (k : ℕ) :
    Tendsto (fun j => primeError (N j) ε (g j) (d j) b (fourierMoment J b) k)
      atTop (𝓝 0) := by
  classical
  let c := fourierMoment J b
  let W (j : ℕ) := markedDivisorWeights ε (N j) k (fun p => principalAngle (g j p))
  let L := (markedProduct ν k).restrict (markedSimplex k)
  have hw' : ShiftLimits.BinIntensitySpec.WeakLimit W L := by
    simpa [W, L] using ComplexShiftLimits.PrimeSimplex.markedFloorLimit Angle ε hε
      (by linarith) k (fun j => (N j : ℕ)) (fun j p => principalAngle (g j p)) ν
      hNat hw hν univ MeasurableSet.univ (by simp)
  have hmass : Tendsto (fun j => (W j univ).toReal) atTop (𝓝 (L univ).toReal) := by
    simpa [BoundedContinuousFunction.coe_one, measureReal_def] using
      hw' (1 : (Fin k → ℝ × Angle) →ᵇ ℝ)
  let C : ℝ := (L univ).toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hmass' : ∀ᶠ j in atTop, (W j univ).toReal < C :=
    hmass.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  have hp2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  let β : ℝ := η / (4 * (2 : ℝ) ^ k * C)
  let τ : ℝ := η / (8 * (2 : ℝ) ^ k)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨a, ha, hb⟩ := ComplexShiftLimits.PrimeSimplex.markedPrimeBoundaryCost
    Angle ε hε (by linarith) k (fun j => (N j : ℕ)) (fun j p => principalAngle (g j p))
    hNat 1 (fun _ _ => 1) (by simp) (ENNReal.ofReal τ) (by positivity)
  let A : Set (Fin k → ℝ × Angle) := sizes ⁻¹' boundaryStrip k a
  have hA : MeasurableSet A := (boundaryStrip_measurable k a).preimage (by fun_prop [sizes])
  have hbd : ∀ᶠ j in atTop, (W j A).toReal < τ := by
    filter_upwards [hb a ha le_rfl] with j hj
    have hj' : W j A < ENNReal.ofReal τ := by
      simpa [A, W, lintegral_const, Measure.restrict_apply_univ] using hj
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hj') ENNReal.ofReal_ne_top).mpr hj' |>.trans_le
      (by rw [ENNReal.toReal_ofReal hτ.le])
  have hlarge : ∀ᶠ j in atTop, (2 : ℝ) ≤ ((N j : ℕ) : ℝ) ^ (a / 2) :=
    tendsto_atTop.mp ((tendsto_rpow_atTop (half_pos ha)).comp
      (tendsto_natCast_atTop_atTop.comp hNat)) 2
  have hsmall := (ComplexShiftLimits.primeSmallRangeLimits N g d B hN hp hE hanti hpos hd hB
    (a / 2) (half_pos ha)).2 J hJ b β hβ
  filter_upwards [hmass', hbd, hlarge, hsmall, (tendsto_atTop.mp hNat) 2] with j hjC hjA hjL hjS hjN
  have hN' : 1 < (N j : ℕ) := by omega
  have hbound (q : Fin k → ↥(largePrimes ε (N j : ℕ))) :
      ‖(tupleWeight q : ℂ) * selectionTest b (tupleMarks (g j) q) *
        (conditionalPrimeTest (g j) (d j) b q - c)‖ ≤
        (tupleWeight q * (β * (2 : ℝ) ^ k)) +
        (A.indicator (fun _ => tupleWeight q) (tupleMarks (g j) q)) * (2 * (2 : ℝ) ^ k) := by
    have hwq := tupleWeight_nonneg q
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwq]
    by_cases hq : tupleWeight q = 0
    · simp [hq]
    have hM : 0 < (N j : ℕ) / ∏ i, (q i : ℕ) := by
      by_contra! h
      have hz : (N j : ℕ) / ∏ i, (q i : ℕ) = 0 := Nat.le_zero.mp h
      exact hq (by simp [tupleWeight, hz])
    have hsel := norm_selectionTest b (tupleMarks (g j) q)
    by_cases hx : tupleMarks (g j) q ∈ A
    · rw [indicator_of_mem hx]
      have hnorm : ‖conditionalPrimeTest (g j) (d j) b q - c‖ ≤ 2 := by
        have hc' : ‖c‖ ≤ 1 := norm_fourierMoment_le_one J b
        exact (norm_sub_le _ _).trans
          (by linarith [norm_conditionalPrimeTest (g j) (d j) b q])
      calc
        _ ≤ tupleWeight q * (2 : ℝ) ^ k * 2 := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg hwq (mul_nonneg hβ.le hp2.le)]
    · rw [indicator_of_notMem hx, zero_mul, add_zero]
      have hsum : ∑ i, piece (N j) (q i) ≤ 1 := by
        rw [tuple_piece_sum q]
        change Real.log ((∏ i, (q i : ℕ) : ℕ) : ℝ) / Real.log (N j : ℕ) ≤ 1
        apply (div_le_one (Real.log_pos (by exact_mod_cast hN'))).mpr
        exact Real.log_le_log (by exact_mod_cast tuple_prod_pos q)
          (by
            have hh : (∏ i, (q i : ℕ)) ≤ (N j : ℕ) :=
              le_of_not_gt (fun hlt => (Nat.div_eq_of_lt hlt).not_gt hM)
            exact_mod_cast hh)
      have hinner : piece (N j) (∏ i, (q i : ℕ)) ≤ 1 - a := by
        have hs : piece (N j) (∏ i, (q i : ℕ)) = ∑ i, piece (N j) (q i) :=
          (tuple_piece_sum q).symm
        rw [hs]
        by_contra! h
        exact hx ⟨h, hsum⟩
      have hinter := quotient_interior hN' (tuple_prod_pos q) ha hjL hinner
      have hle : (⟨_, hM⟩ : ShiftSpec.Positive) ≤ N j := Nat.div_le_self _ _
      have htest : ‖conditionalPrimeTest (g j) (d j) b q - c‖ ≤ β := by
        rw [conditionalPrimeTest, dite_eq_left hM]
        exact (hjS ⟨_, hM⟩ hinter hle).le
      calc
        _ ≤ tupleWeight q * (2 : ℝ) ^ k * β := by gcongr
        _ = _ := by ring
  rw [dist_zero_right, primeError]
  calc
    _ ≤ ∑ q, ‖(tupleWeight q : ℂ) * selectionTest b (tupleMarks (g j) q) *
        (conditionalPrimeTest (g j) (d j) b q - c)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q _ => hbound q
    _ = (W j univ).toReal * (β * (2 : ℝ) ^ k) + (W j A).toReal * (2 * (2 : ℝ) ^ k) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        tupleWeight_sum ε (N j) k (g j) A hA]
      simpa [W] using congrArg
        (fun x : ℝ => x * (β * (2 : ℝ) ^ k) + (W j A).toReal * (2 * (2 : ℝ) ^ k))
        (tupleWeight_sum ε (N j) k (g j) univ MeasurableSet.univ)
    _ < C * (β * (2 : ℝ) ^ k) + τ * (2 * (2 : ℝ) ^ k) := by gcongr
    _ < η := by
      have h1 : C * (β * (2 : ℝ) ^ k) = η / 4 := by
        dsimp [β]
        field_simp
      have h2 : τ * (2 * (2 : ℝ) ^ k) = η / 4 := by
        dsimp [τ]
        field_simp
        <;> ring
      rw [h1, h2]
      linarith

private theorem integrable_character {X : Type*} [MeasurableSpace X]
    {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ} (hf : Measurable f) (b : ℤ) :
    Integrable (fun x => character b (f x)) m :=
  (integrable_const (1 : ℝ)).mono'
    (((continuous_character b).measurable.comp hf).aestronglyMeasurable)
    (ae_of_all _ fun _ => (norm_character _ _).le)

private theorem joint_of_error {X : Type*} [MeasurableSpace X]
    (m : ℕ → Measure X) [∀ j, IsFiniteMeasure (m j)]
    (S L : ℕ → X → ℝ) (z : ℕ → ℝ) (c l : ℂ) (b : ℤ)
    (hS : ∀ j, Measurable (S j)) (hL : ∀ j, Measurable (L j))
    (hlarge : Tendsto (fun j => ∫ x, character b (L j x - z j) ∂m j)
      atTop (𝓝 l))
    (herr : Tendsto (fun j => ∫ x, (character b (S j x) - c) *
      character b (L j x) ∂m j) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, character b (S j x) * character b (L j x - z j) ∂m j)
      atTop (𝓝 (c * l)) := by
  have he : Tendsto (fun j => (∫ x, (character b (S j x) - c) *
      character b (L j x) ∂m j) * character b (-z j)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp herr ε hε] with j hj
    simpa only [dist_zero_right, norm_mul, norm_character, mul_one] using hj
  have h := (tendsto_const_nhds.mul hlarge : Tendsto _ _ (𝓝 (c * l))).add he
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with j
  have hL' : Integrable (fun x => character b (L j x - z j)) (m j) :=
    integrable_character ((hL j).sub measurable_const) b
  have hp : Integrable (fun x => character b (S j x) * character b (L j x - z j)) (m j) := by
    simp_rw [← character_add]
    exact integrable_character ((hS j).add ((hL j).sub (measurable_const (a := z j)))) b
  have heq (x : X) : (character b (S j x) - c) * character b (L j x) * character b (-z j) =
      character b (S j x) * character b (L j x - z j) - c * character b (L j x - z j) := by
    rw [sub_eq_add_neg (L j x), character_add, ← sub_mul, mul_assoc]
  rw [← integral_mul_const, integral_congr_ae (ae_of_all _ heq),
    integral_sub hp (hL'.const_mul c), integral_const_mul]
  abel

open NoiseSpec (PartSize IsIntervalStepMark poissonDirichletOne)
open SmallPartMomentsSpec
open ShiftLimits.ListsSpec (LengthSequence)
open ShiftLimits.StickIntensitySpec (simplexIntensity)
open PartitionRemainderSpec (remainingLengths)

open private zeroSelected zeroSelected_memℓp leftMeasure rightMeasure lintegral_leftMeasure
  lintegral_rightMeasure measurable_remainingLengths measurable_scaleSample scaleSample
  rightMeasure_fst ae_intensity_mem simplexIntensitySigmaFinite
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionRemainder
open private selectedLengths measurable_selectedLengths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
open private principalAngle_one_coe smallMark_step from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallPartMoments
open private centeredPartSum centeredPartSum_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallFourier

local notation "PD" => (poissonDirichletOne : Measure LengthSequence)

private theorem smallAngle_zero_of_large {K : PartSize → Circle} {d x : ℝ} (h : d < x) :
    (principalAngle (NoiseSpec.extendMark (smallMark K d) x) : ℝ) = 0 := by
  unfold NoiseSpec.extendMark
  split
  · simp [smallMark, h.not_ge, principalAngle_one_coe]
  · exact principalAngle_one_coe

private theorem smallMark_finiteSupport {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (d : ℝ) {a : ℕ → ℝ} (ha : Memℓp a 1) :
    (Function.support (fun i => (principalAngle (NoiseSpec.extendMark (smallMark K d) (a i)) : ℝ))).Finite := by
  obtain ⟨r, hr, hz⟩ := (smallMark_step hK d).2
  refine (ShiftLimits.finite_lengthIndices_above ha hr).subset ?_
  intro i hi
  by_contra! h
  apply hi
  change (principalAngle (NoiseSpec.extendMark (smallMark K d) (a i)) : ℝ) = 0
  unfold NoiseSpec.extendMark
  split
  · rw [hz _ (le_of_not_gt (show ¬ r < a i from h)), principalAngle_one_coe]
  · exact principalAngle_one_coe

private theorem smallSum_delete {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {d ε : ℝ} (hd : d ≤ ε) {k : ℕ} (e : Fin k ↪ ℕ) (a : LengthSequence)
    (ha : ∀ i, 0 ≤ a i) (he : ∀ i, ε < a (e i)) :
    smallSum K d 1 (remainingLengths e a) = smallSum K d 1 a := by
  let f (x : ℝ) := (principalAngle (NoiseSpec.extendMark (smallMark K d) x) : ℝ)
  have h0 : f 0 = 0 := by simp [f, NoiseSpec.extendMark, principalAngle_one_coe]
  have hnonneg (i : ℕ) : 0 ≤ zeroSelected e a i := by
    by_cases hi : i ∈ range e <;> simp [zeroSelected, hi, ha]
  have hpoint (i : ℕ) : f (zeroSelected e a i) = f (a i) := by
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [zeroSelected, ite_eq_left (mem_range_self j), h0]
      exact (smallAngle_zero_of_large (hd.trans_lt (he j))).symm
    · simp [zeroSelected, hi]
  simp only [smallSum, one_mul]
  change (∑ᶠ i, f (ShiftLimits.ListsSpec.rankedLengths (zeroSelected e a) i)) =
    ∑ᶠ i, f (a i)
  have hf1 : (Function.support (fun i : ℕ =>
      f (ShiftLimits.ListsSpec.rankedLengths (zeroSelected e a) i))).Finite :=
    smallMark_finiteSupport hK d (lp.memℓp _)
  have hf2 : (Function.support (fun i : ℕ => f (a i))).Finite :=
    smallMark_finiteSupport hK d (lp.memℓp a)
  calc
    _ = ∑' i : ℕ, f (ShiftLimits.ListsSpec.rankedLengths (zeroSelected e a) i) :=
      (tsum_eq_finsum hf1).symm
    _ = ∑' i : ℕ, f (zeroSelected e a i) :=
      ShiftLimits.tsum_comp_rankedLengths (zeroSelected_memℓp e a) hnonneg f h0
    _ = ∑' i : ℕ, f (a i) := tsum_congr hpoint
    _ = _ := tsum_eq_finsum hf2

/-- The factorial sampling identity for an integrable complex test of the selected sizes and remainder. -/
private theorem factorialRemainder_integral {k : ℕ} (hk : 0 < k)
    {F : (Fin k → ℝ) × LengthSequence → ℂ} (hF : Measurable F)
    (hI : Integrable F (rightMeasure k)) :
    (∫ a, ∑' e : Fin k ↪ ℕ, F (selectedLengths e a, remainingLengths e a) ∂PD) =
      ∫ x, ∫ a, F (x, (1 - ∑ i, x i) • a) ∂PD ∂simplexIntensity 0 k := by
  have hEq : leftMeasure k = rightMeasure k := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_leftMeasure hf, lintegral_rightMeasure hf]
    exact ComplexShiftLimits.poissonDirichletOneFactorialRemainder k hk f hf
  have hI' : Integrable F (leftMeasure k) := hEq ▸ hI
  let f (e : Fin k ↪ ℕ) (a : LengthSequence) := F (selectedLengths e a, remainingLengths e a)
  have hm (e : Fin k ↪ ℕ) :=
    (measurable_selectedLengths e).prodMk (measurable_remainingLengths e)
  let ρ (e : Fin k ↪ ℕ) :=
    Measure.map (fun a => (selectedLengths e a, remainingLengths e a)) PD
  have hnorm (e : Fin k ↪ ℕ) :
      (∫⁻ a, ‖f e a‖ₑ ∂PD) = ∫⁻ z, ‖F z‖ₑ ∂ρ e :=
    (lintegral_map hF.enorm (hm e)).symm
  have hsum : (∑' e, ∫⁻ a, ‖f e a‖ₑ ∂PD) ≠ ∞ := by
    simp_rw [hnorm]
    rw [← lintegral_sum_measure]
    exact hI'.2.ne
  have hint (e : Fin k ↪ ℕ) : (∫ a, f e a ∂PD) = ∫ z, F z ∂ρ e :=
    (integral_map (hm e).aemeasurable hF.aestronglyMeasurable).symm
  change (∫ a, ∑' e, f e a ∂PD) = _
  rw [integral_tsum (f := f) (fun e => (hF.comp (hm e)).aestronglyMeasurable) hsum]
  simp_rw [hint]
  change Integrable F (Measure.sum ρ) at hI'
  rw [← integral_sum_measure hI']
  change (∫ z, F z ∂leftMeasure k) = _
  rw [hEq]
  letI := simplexIntensitySigmaFinite k
  change (∫ z, F z ∂((simplexIntensity 0 k).prod PD).map (scaleSample (k := k))) = _
  rw [integral_map (measurable_scaleSample k).aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure hF.aestronglyMeasurable
    (measurable_scaleSample k).aemeasurable).mp hI)

open private aboveCutoff simplexIntensity_restrict from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FactorialIntensity
open private simplexIntensity_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinLaws

private theorem selectionIntensity_le (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (k : ℕ) :
    (simplexIntensity 0 k).restrict (aboveCutoff ε k) ≤ pieceProduct ε k := by
  letI : Fact (0 < ε) := ⟨hε⟩
  letI : Fact (ε < 1) := ⟨hε'⟩
  rw [simplexIntensity_restrict hε.le, ← simplexIntensity_eq ε k]
  exact Measure.restrict_le_self

private theorem measurable_aboveCutoff (ε : ℝ) (k : ℕ) :
    MeasurableSet (aboveCutoff ε k) := by
  rw [show aboveCutoff ε k = ⋂ i : Fin k, {x | ε < x i} by ext x; simp [aboveCutoff]]
  exact MeasurableSet.iInter fun _ => measurableSet_lt measurable_const (measurable_pi_apply _)


open private continuous_selectionTest selectedParts allLarge partitionOrder partitionOrder_finite partitionOrder_zero
  measurable_principalAngle measurable_truncatedAngleSum
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private densityFinite from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
open private densityClosedBoundarySmall boundaryStrip_subset_closed
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimeSimplex

private def stepAngles (K : PartSize → Circle) (a : LengthSequence) : ℕ → Angle :=
  fun i => principalAngle (NoiseSpec.extendMark K (a i))

private theorem measurable_stepAngles {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Measurable (stepAngles K) :=
  measurable_pi_iff.mpr fun i => measurable_principalAngle.comp
    ((ComplexShiftLimits.measurableExtendMark hK).comp
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable)

private theorem measurable_stepLarge {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {ε : ℝ} (hε : 0 < ε) : Measurable (stepLargeAngleSum ε K) := by
  have h := (measurable_truncatedAngleSum ε hε).comp
    (measurable_id.prodMk (measurable_stepAngles hK))
  change Measurable (fun a : LengthSequence => ∑ᶠ i : ℕ,
    if ε < a i then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ) else 0)
  simpa only [NoiseDataSpec.truncatedAngleSum, one_mul, stepAngles,
    Function.comp_def, id_eq] using h

private def stepSelection (K : PartSize → Circle) (b : ℤ) {k : ℕ}
    (x : Fin k → ℝ) : ℂ :=
  selectionTest b (fun i => (x i, principalAngle (NoiseSpec.extendMark K (x i))))

private theorem measurable_stepSelection {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (b : ℤ) (k : ℕ) : Measurable (stepSelection K b (k := k)) :=
  (continuous_selectionTest b k).measurable.comp
    (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk
      (measurable_principalAngle.comp ((ComplexShiftLimits.measurableExtendMark hK).comp
        (measurable_pi_apply i))))

private def stepSmallTest (K : PartSize → Circle) (d s : ℝ) (b : ℤ) (a : LengthSequence) : ℂ :=
  character b (centeredPartSum K d s a)

private theorem measurable_stepSmallTest {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    (d s : ℝ) (b : ℤ) : Measurable (stepSmallTest K d s b) := by
  have h (a : LengthSequence) :
      smallSum K d s a = ∑' i, (principalAngle (NoiseSpec.extendMark (smallMark K d) (s * a i)) : ℝ) := by
    exact (tsum_eq_finsum (smallMark_finiteSupport hK d (lp.memℓp (s • a)))).symm
  have hm : Measurable (smallSum K d s) := by
    rw [funext h]
    exact Measurable.tsum fun i => measurable_subtype_coe.comp (measurable_principalAngle.comp
      ((ComplexShiftLimits.measurableExtendMark (smallMark_step hK d)).comp
        (measurable_const.mul (lp.lipschitzWith_one_eval 1 i).continuous.measurable)))
  exact (continuous_character b).measurable.comp (hm.sub_const _)

/-- Removing the selected large parts leaves the small-angle sum unchanged. -/
private theorem step_term_eq {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {ε d : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hd : d ≤ ε) (b : ℤ) (c : ℂ)
    {k : ℕ} (hk : 0 < k) :
    (∫ a, (stepSmallTest K d 1 b a - c) * partitionOrder ε b k (a, stepAngles K a) ∂PD) =
      ∫ x, stepSelection K b x *
        (SmallFourierSpec.smallPartFourier K d (1 - ∑ i, x i) b - c)
        ∂(simplexIntensity 0 k).restrict (aboveCutoff ε k) := by
  let U := aboveCutoff ε k
  let F : (Fin k → ℝ) × LengthSequence → ℂ := fun z =>
    U.indicator (stepSelection K b) z.1 * (stepSmallTest K d 1 b z.2 - c)
  have hU : MeasurableSet U := measurable_aboveCutoff ε k
  have hF : Measurable F :=
    (((measurable_stepSelection hK b k).indicator hU).comp measurable_fst).mul
      (((measurable_stepSmallTest hK d 1 b).comp measurable_snd).sub measurable_const)
  letI : Fact (0 < ε) := ⟨hε⟩
  letI : Fact (ε < 1) := ⟨hε'⟩
  letI : IsFiniteMeasure (pieceDensity ε) := inferInstanceAs (IsFiniteMeasure ((densityFinite ε : FiniteMeasure ℝ) : Measure ℝ))
  letI : IsFiniteMeasure (pieceProduct ε k) := by unfold pieceProduct; infer_instance
  have hfinite : IsFiniteMeasure ((simplexIntensity 0 k).restrict U) :=
    isFiniteMeasure_of_le _ (selectionIntensity_le ε hε hε' k)
  have hIP : Integrable F ((rightMeasure k).restrict (Prod.fst ⁻¹' U)) := by
    letI : IsFiniteMeasure ((rightMeasure k).restrict (Prod.fst ⁻¹' U)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, ← Measure.map_apply measurable_fst hU, rightMeasure_fst]
      simpa [Measure.restrict_apply_univ] using hfinite.measure_univ_lt_top
    refine (integrable_const ((2 : ℝ) ^ k * (1 + ‖c‖))).mono' hF.aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    have hs : ‖stepSmallTest K d 1 b z.2 - c‖ ≤ 1 + ‖c‖ := by
      exact (norm_sub_le _ _).trans (by rw [stepSmallTest, norm_character])
    by_cases hz : z.1 ∈ U
    · simp only [F, indicator_of_mem hz, norm_mul]
      exact mul_le_mul (norm_selectionTest b _) hs (norm_nonneg _) (by positivity)
    · simp only [F, indicator_of_notMem hz, zero_mul, norm_zero]
      positivity
  have hI : Integrable F (rightMeasure k) := by
    have h := IntegrableOn.integrable_indicator hIP (hU.preimage measurable_fst)
    apply h.congr
    exact ae_of_all _ fun z => by
      by_cases hz : z.1 ∈ U <;> simp [F, hz, indicator_of_mem, indicator_of_notMem]
  have hright :
      (∫ x, ∫ a, F (x, (1 - ∑ i, x i) • a) ∂PD ∂simplexIntensity 0 k) =
        ∫ x, stepSelection K b x *
          (SmallFourierSpec.smallPartFourier K d (1 - ∑ i, x i) b - c)
          ∂(simplexIntensity 0 k).restrict U := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : x ∈ U
    · simp only [F, indicator_of_mem hx]
      let s : ℝ := 1 - ∑ i, x i
      have ht : Integrable (stepSmallTest K d s b) PD :=
        (integrable_const (1 : ℝ)).mono' (measurable_stepSmallTest hK d s b).aestronglyMeasurable
          (ae_of_all _ fun a => (norm_character b _).le)
      have hexp (a : LengthSequence) : stepSmallTest K d 1 b (s • a) = stepSmallTest K d s b a := by
        simp [stepSmallTest, centeredPartSum, smallSum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      change (∫ a, stepSelection K b x * (stepSmallTest K d 1 b (s • a) - c) ∂PD) = _
      simp_rw [hexp]
      rw [integral_const_mul, integral_sub ht (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    · simp [F, indicator_of_notMem hx]
  rw [← hright, ← factorialRemainder_integral hk hF hI]
  apply integral_congr_ae
  filter_upwards [ComplexShiftLimits.poissonDirichletOneParts] with a ha
  unfold partitionOrder
  rw [← tsum_mul_left]
  apply tsum_congr
  intro e
  change (stepSmallTest K d 1 b a - c) *
    (allLarge ε).indicator (selectionTest b) (selectedParts e (a, stepAngles K a)) =
      F (selectedLengths e a, remainingLengths e a)
  by_cases he : selectedLengths e a ∈ U
  · have he' : selectedParts e (a, stepAngles K a) ∈ allLarge ε := he
    have hs := smallSum_delete hK hd e a (fun i => (ha.1 i).1.le) he
    simp only [indicator_of_mem he', F, indicator_of_mem he, stepSmallTest, centeredPartSum, hs]
    exact mul_comm _ _
  · have he' : selectedParts e (a, stepAngles K a) ∉ allLarge ε := he
    simp [F, indicator_of_notMem he, indicator_of_notMem he']

open private measurable_selectedParts measurable_allLarge from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge

private theorem step_count (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ a ∂PD, ((ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hε).toFinset).card ≤ ⌊ε⁻¹⌋₊ := by
  filter_upwards [ComplexShiftLimits.poissonDirichletOneParts] with a ha
  apply Nat.le_floor
  rw [← Set.ncard_eq_toFinset_card _ (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hε)]
  change (Nat.card {i : ℕ // ε < a i} : ℝ) ≤ ε⁻¹
  simpa only [one_div] using (ShiftLimits.retainedLengths_card_le (fun i => a i) ε
    (lp.memℓp a) (fun i => (ha.1 i).1.le) ha.2.le hε).2

private theorem stepError_expansion {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {ε : ℝ} (hε : 0 < ε) (d : ℝ) (b : ℤ) (c : ℂ) :
    (∫ a, (stepSmallTest K d 1 b a - c) * character b (stepLargeAngleSum ε K a) ∂PD) =
      ∑ k ∈ Finset.range (⌊ε⁻¹⌋₊ + 1),
        (∫ a, (stepSmallTest K d 1 b a - c) *
          partitionOrder ε b k (a, stepAngles K a) ∂PD) / (k.factorial : ℂ) := by
  classical
  let M := ⌊ε⁻¹⌋₊
  let f (a : LengthSequence) := stepSmallTest K d 1 b a - c
  have hcount := step_count ε hε
  have hpoint : ∀ᵐ a ∂PD, f a * character b (stepLargeAngleSum ε K a) =
      ∑ k ∈ Finset.range (M + 1), (f a * partitionOrder ε b k (a, stepAngles K a)) /
        (k.factorial : ℂ) := by
    filter_upwards [hcount] with a ha
    let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hε).toFinset
    have hsum : stepLargeAngleSum ε K a = ∑ i ∈ s, (stepAngles K a i : ℝ) := by
      change (∑ᶠ i, if ε < a i then (stepAngles K a i : ℝ) else 0) = _
      rw [finsum_eq_sum_of_support_subset _ (s := s) (by
        intro i hi
        by_contra hn
        exact hi (ite_eq_right (by simpa [s] using hn)))]
      exact Finset.sum_congr rfl fun i hi => ite_eq_left (by simpa [s] using hi)
    rw [hsum, finiteFourierExpansion b s _ M ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [partitionOrder_finite ε hε, ← mul_div_assoc]
  have hI (k : ℕ) : Integrable (fun a => f a * partitionOrder ε b k (a, stepAngles K a)) PD := by
    refine (integrable_const ((1 + ‖c‖) * ((M : ℝ) ^ k * 2 ^ k))).mono' ?_ ?_
    · have ho : Measurable (partitionOrder ε b k) := by
        exact Measurable.tsum fun e => ((continuous_selectionTest b k).measurable.indicator
          (measurable_allLarge ε)).comp (measurable_selectedParts e)
      exact (((measurable_stepSmallTest hK d 1 b).sub measurable_const).mul
        (ho.comp (measurable_id.prodMk (measurable_stepAngles hK)))).aestronglyMeasurable
    · filter_upwards [hcount] with a ha
      have hfa : ‖f a‖ ≤ 1 + ‖c‖ := (norm_sub_le _ _).trans
        (by rw [stepSmallTest, norm_character])
      let s := (ShiftLimits.finite_lengthIndices_above (lp.memℓp a) hε).toFinset
      have hcard : Fintype.card (Fin k ↪ ↥s) ≤ M ^ k := by
        calc
          _ ≤ Fintype.card (Fin k → ↥s) := Fintype.card_le_of_injective _ DFunLike.coe_injective
          _ = s.card ^ k := by simp
          _ ≤ M ^ k := Nat.pow_le_pow_left ha _
      rw [norm_mul, partitionOrder_finite ε hε]
      apply mul_le_mul hfa _ (norm_nonneg _) (by positivity)
      change ‖∑ e : Fin k ↪ ↥s, ∏ i, (character b (stepAngles K a (e i)) - 1)‖ ≤ _
      calc
        _ ≤ ∑ e : Fin k ↪ ↥s, ‖selectionTest b (fun i => (a (e i), stepAngles K a (e i)))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _ : Fin k ↪ ↥s, (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun _ _ => norm_selectionTest b _
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          gcongr
          exact_mod_cast hcard
  change (∫ a, f a * _ ∂PD) = _
  rw [integral_congr_ae hpoint, integral_finsetSum _ (fun k _ => (hI k).div_const _)]
  simp only [integral_div]
  rfl

private theorem norm_smallPartFourier {K : PartSize → Circle} (d s : ℝ) (b : ℤ) :
    ‖SmallFourierSpec.smallPartFourier K d s b‖ ≤ 1 := by
  change ‖∫ a, stepSmallTest K d s b a ∂PD‖ ≤ 1
  simpa using (norm_integral_le_of_norm_le_const (μ := PD) (C := 1)
    (f := stepSmallTest K d s b) (ae_of_all _ fun a => (norm_character _ _).le))

/-- The remainder scale is bounded below off the boundary strip, where the small test converges uniformly. -/
private theorem stepOrderError_tendsto (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (K : ℕ → PartSize → Circle) (d : ℕ → ℝ) (B : JumpMeasure)
    (hK : ∀ j, IsIntervalStepMark (K j)) (hanti : Antitone d) (hpos : ∀ j, 0 < d j)
    (hd : Tendsto d atTop (𝓝 0))
    (hB : Tendsto (fun j => smallEnergy (K j) (d j)) atTop (𝓝 B))
    (J : ProbabilityMeasure Circle) (hJ : IsJumpLaw B J) (b : ℤ) (k : ℕ) :
    Tendsto (fun j => ∫ a, (stepSmallTest (K j) (d j) 1 b a - fourierMoment J b) *
      partitionOrder ε b k (a, stepAngles (K j) a) ∂PD) atTop (𝓝 0) := by
  let c := fourierMoment J b
  cases k with
  | zero =>
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [(ComplexShiftLimits.partSmallRangeLimits K d B hK hanti hpos hd hB 1
      zero_lt_one).2 J hJ b η hη] with j hj
    have hI : Integrable (stepSmallTest (K j) (d j) 1 b) PD :=
      (integrable_const (1 : ℝ)).mono' (measurable_stepSmallTest (hK j) _ _ _).aestronglyMeasurable
        (ae_of_all _ fun a => (norm_character _ _).le)
    simp only [dist_zero_right, partitionOrder_zero, mul_one]
    rw [integral_sub hI (integrable_const c)]
    rw [integral_const, probReal_univ, one_smul]
    change ‖SmallFourierSpec.smallPartFourier (K j) (d j) 1 b - fourierMoment J b‖ < η
    exact hj 1 ⟨le_rfl, le_rfl⟩
  | succ k =>
    let n := k + 1
    letI : Fact (0 < ε) := ⟨hε⟩
    letI : Fact (ε < 1) := ⟨hε'⟩
    letI : IsFiniteMeasure (pieceDensity ε) := inferInstanceAs (IsFiniteMeasure ((densityFinite ε : FiniteMeasure ℝ) : Measure ℝ))
    letI : IsFiniteMeasure (pieceProduct ε n) := by unfold pieceProduct; infer_instance
    let m := (simplexIntensity 0 n).restrict (aboveCutoff ε n)
    have hm : m ≤ pieceProduct ε n := selectionIntensity_le ε hε hε' n
    letI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
    let C : ℝ := m.real univ + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hpow : 0 < (2 : ℝ) ^ n := by positivity
    rw [Metric.tendsto_nhds]
    intro η hη
    let β := η / (4 * (2 : ℝ) ^ n * C)
    let τ := η / (8 * (2 : ℝ) ^ n)
    have hβ : 0 < β := by dsimp [β]; positivity
    have hτ : 0 < τ := by dsimp [τ]; positivity
    obtain ⟨α, hα, hstrip⟩ := densityClosedBoundarySmall ε n (ENNReal.ofReal τ) (by positivity)
    let A := boundaryStrip n α
    have hA : MeasurableSet A := boundaryStrip_measurable n α
    have hcost : m.real A < τ := by
      have hh : m A < ENNReal.ofReal τ :=
        ((Measure.le_iff'.mp hm A).trans
          (measure_mono (boundaryStrip_subset_closed le_rfl))).trans_lt hstrip
      rw [measureReal_def, ← ENNReal.toReal_ofReal hτ.le]
      exact (ENNReal.toReal_lt_toReal hh.ne_top ENNReal.ofReal_ne_top).mpr hh
    have hremainder : ∀ᵐ x ∂m, 0 ≤ ∑ i, x i ∧ ∑ i, x i < 1 := by
      have h' := (ae_intensity_mem n).filter_mono (ae_restrict_le :
        ae m ≤ ae (simplexIntensity 0 n))
      exact h'.mono fun x hx => ⟨Finset.sum_nonneg (fun i _ => (hx.1 i).le), hx.2⟩
    let G : (Fin n → ℝ) → ℝ :=
      fun x => β * 2 ^ n + A.indicator (fun _ => 2 * 2 ^ n) x
    have hG : Integrable G m := (integrable_const _).add ((integrable_const _).indicator hA)
    filter_upwards [(ComplexShiftLimits.partSmallRangeLimits K d B hK hanti hpos hd hB α hα).2 J hJ b β hβ,
      hd.eventually (gt_mem_nhds hε)] with j hj hjd
    rw [dist_zero_right, step_term_eq (hK j) hε hε' hjd.le b c (Nat.succ_pos k)]
    have hbnd : ∀ᵐ x ∂m,
        ‖stepSelection (K j) b x *
          (SmallFourierSpec.smallPartFourier (K j) (d j) (1 - ∑ i, x i) b - c)‖ ≤ G x := by
      filter_upwards [hremainder] with x hx
      rw [norm_mul]
      have hsel : ‖stepSelection (K j) b x‖ ≤ (2 : ℝ) ^ n := norm_selectionTest _ _
      by_cases hx' : x ∈ A
      · have hc : ‖c‖ ≤ 1 := norm_fourierMoment_le_one J b
        have hnorm : ‖SmallFourierSpec.smallPartFourier (K j) (d j) (1 - ∑ i, x i) b - c‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [norm_smallPartFourier (K := K j) (d j) (1 - ∑ i, x i) b])
        simp only [G, indicator_of_mem hx']
        calc
          _ ≤ (2 : ℝ) ^ n * 2 := mul_le_mul hsel hnorm (norm_nonneg _) hpow.le
          _ ≤ _ := by linarith [mul_nonneg hβ.le hpow.le]
      · have hsum : ∑ i, x i ≤ 1 - α :=
          le_of_not_gt (fun ht => hx' ⟨ht, hx.2.le⟩)
        have hnorm := (hj (1 - ∑ i, x i) ⟨by linarith, by linarith [hx.1]⟩).le
        simp only [G, indicator_of_notMem hx', add_zero]
        rw [mul_comm β]
        exact mul_le_mul hsel hnorm (norm_nonneg _) hpow.le
    calc
      _ ≤ ∫ x, G x ∂m := norm_integral_le_of_norm_le hG hbnd
      _ = m.real univ * (β * 2 ^ n) + m.real A * (2 * 2 ^ n) := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
          integral_indicator hA, integral_const, setIntegral_const]
        simp [smul_eq_mul]
      _ < C * (β * 2 ^ n) + τ * (2 * 2 ^ n) := by dsimp [C]; gcongr <;> linarith
      _ < η := by
        have h1 : C * (β * (2 : ℝ) ^ n) = η / 4 := by dsimp [β]; field_simp
        have h2 : τ * (2 * (2 : ℝ) ^ n) = η / 4 := by dsimp [τ]; field_simp <;> ring
        rw [h1, h2]
        linarith

end
end ComplexShiftLimits.MarkedSeparation

namespace ComplexShiftLimits

open MarkedSeparation MarkedSeparationSpec NoiseDataSpec MarkedLargeSpec
open private finite_ambientStrip ambientStrip_fst from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLarge
open private centeredPartSum_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SmallFourier
open NoiseSpec (fourierMoment)
open ShiftLimits.BinIntensitySpec (pieceDensity)

theorem primeSeparation : primeSeparationStatement := by
  intro ε hε hε' N g d B J μ κ _ hN hp hE hanti hpos hd hB hJ hm hμ hw b
  haveI : IsFiniteMeasure (ambientStrip ε μ) := finite_ambientStrip ε hε hm
  have hNat : Tendsto (fun j => (N j : ℕ)) atTop atTop := tendsto_PNat_val_atTop_atTop.comp hN
  let c := fourierMoment J b
  refine joint_of_error _ _ _ _ c _ b (fun _ => measurable_of_countable _)
    (fun _ => measurable_of_countable _) (MarkedLarge.primeLimit ε hε hε' N g μ κ hm hμ hNat hw b) ?_
  have horders := tendsto_finsetSum (Finset.range (⌊ε⁻¹⌋₊ + 1)) fun k _ =>
    (primeOrderError_tendsto ε hε hε' N g d B J (ambientStrip ε μ) hN hNat hp hE
      hanti hpos hd hB hJ hw (ambientStrip_fst ε hε hm) b k).div_const (k.factorial : ℂ)
  simp only [zero_div, Finset.sum_const_zero] at horders
  apply horders.congr'
  filter_upwards [(tendsto_atTop.mp hNat) 2, hd.eventually (gt_mem_nhds hε)] with j hj hjd
  exact (primeError_expansion (by omega) hε hjd.le (g j) b c).symm

theorem stepSeparation : stepSeparationStatement := by
  intro ε hε hε' K d B J μ κ _ hK hanti hpos hd hB hJ hm hμ hw b
  let c := fourierMoment J b
  refine joint_of_error _ _ _ _ c _ b
    (fun j => centeredPartSum_measurable (hK j) (d j) zero_lt_one)
    (fun j => measurable_stepLarge (hK j) hε)
    (MarkedLarge.stepLimit ε hε hε' K μ κ hK hm hμ hw b) ?_
  have horders := tendsto_finsetSum (Finset.range (⌊ε⁻¹⌋₊ + 1)) fun k _ =>
    (stepOrderError_tendsto ε hε (by linarith) K d B hK hanti hpos hd hB J hJ b k).div_const
      (k.factorial : ℂ)
  simp only [zero_div, Finset.sum_const_zero] at horders
  exact horders.congr (fun j => (stepError_expansion (hK j) hε (d j) b c).symm)


end ComplexShiftLimits
