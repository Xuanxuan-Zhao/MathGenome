import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DivisorCorrections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch06.ConvergingTogether
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ArithmeticShiftLaws

open DivisorCorrectionsSpec ResidueSpecs
noncomputable section
open Classical

set_option backward.isDefEq.respectTransparency false

abbrev primeCorrection := DivisorCorrectionsSpec.primeCorrection
abbrev logDivisorCorrection := DivisorCorrectionsSpec.logDivisorCorrection
abbrev divisorRatio := DivisorCorrectionsSpec.divisorRatio
abbrev divisorRatioTail := DivisorCorrectionsSpec.divisorRatioTail
abbrev residueCorrections := DivisorCorrectionsSpec.residueCorrections
abbrev integerCorrections := DivisorCorrectionsSpec.integerCorrections
abbrev affineCorrections := DivisorCorrectionsSpec.affineCorrections

private theorem dividesNat (d : ℕ) [NeZero d] (n : ℕ) :
    dividesValue d (diagonalValue n) ↔ d ∣ n := by
  change residueValue d (n : ProfiniteInt) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem primeSumNat (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑' p : Nat.Primes, f (valuationValue p (diagonalValue n))) =
      ∑ p ∈ n.primeFactors, f (n.factorization p) := by
  have hv (p : Nat.Primes) : valuationValue p (diagonalValue n) = n.factorization p.val :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast p n
  simp_rw [hv]
  change (∑' p : {p // Nat.Prime p}, f (n.factorization p.val)) = _
  rw [tsum_eq_sum (s := n.primeFactors.subtype Nat.Prime)]
  · exact Finset.sum_subtype_of_mem (fun p => f (n.factorization p))
      (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  · intro p hp
    have hnp : p.val ∉ n.primeFactors := by simpa using hp
    rw [show n.factorization p.val = 0 from Finsupp.notMem_support_iff.mp
      (by simpa only [Nat.support_factorization] using hnp), hf]

private theorem primeIdentity (n : ℕ) :
    primeCorrection (diagonalValue n) =
      (CountingFunctionsSpec.bigOmega n : ℝ) - CountingFunctionsSpec.omega n := by
  unfold primeCorrection DivisorCorrectionsSpec.primeCorrection
  rw [primeSumNat n excess (by simp [excess])]
  change _ = ((∑ p ∈ n.primeFactors, n.factorization p : ℕ) : ℝ) - n.primeFactors.card
  have hc : (n.primeFactors.card : ℝ) = ∑ _ ∈ n.primeFactors, (1 : ℝ) := by simp
  rw [Nat.cast_sum, hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp))
  simp [excess, Nat.cast_sub h]

private theorem logExcess_eq (k : ℕ) (hk : 0 < k) :
    logExcess k = Real.log ((k : ℝ) + 1) / Real.log 2 - 1 := by
  by_cases h : 2 ≤ k
  · rw [logExcess, ite_eq_left h, Real.log_div (by positivity) (by norm_num), sub_div,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  · have : k = 1 := by omega
    subst k
    norm_num [logExcess, (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']

private theorem logIdentity (n : ℕ) (hn : 0 < n) :
    logDivisorCorrection (diagonalValue n) =
      Real.log (CountRowsSpec.divisorCount n : ℝ) / Real.log 2 - CountingFunctionsSpec.omega n := by
  unfold logDivisorCorrection DivisorCorrectionsSpec.logDivisorCorrection
  rw [primeSumNat n logExcess (by simp [logExcess])]
  change _ = Real.log (n.divisors.card : ℝ) / Real.log 2 - n.primeFactors.card
  have hc : (n.primeFactors.card : ℝ) = ∑ _ ∈ n.primeFactors, (1 : ℝ) := by simp
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, Real.log_prod (fun p _ => by positivity),
    Finset.sum_div, hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [logExcess_eq _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by simpa only [Nat.support_factorization] using hp))), Nat.cast_add, Nat.cast_one]

private theorem ratioIdentity (n : ℕ) (hn : 0 < n) :
    divisorRatio (diagonalValue n) = (CountRowsSpec.divisorSum n : ℝ) / n := by
  have hmem (d : ℕ+) : d ∈ n.divisors.subtype (0 < ·) ↔ d.val ∣ n := by
    change (⟨d.val, d.pos⟩ : {x : ℕ // 0 < x}) ∈ n.divisors.subtype (0 < ·) ↔ _
    simp [Nat.mem_divisors, hn.ne']
  unfold divisorRatio DivisorCorrectionsSpec.divisorRatio
  change (∑' d : {d : ℕ // 0 < d}, divisorTerm ⟨d.val, d.property⟩ (diagonalValue n)).toReal = _
  rw [tsum_eq_sum (s := n.divisors.subtype (0 < ·))]
  · have ht (d : {d : ℕ // 0 < d}) (hd : d ∈ n.divisors.subtype (0 < ·)) :
        divisorTerm ⟨d.val, d.property⟩ (diagonalValue n) = (d.val : ℝ≥0∞)⁻¹ := by
      letI : NeZero d.val := ⟨d.property.ne'⟩
      exact ite_eq_left ((dividesNat d.val n).mpr ((hmem ⟨d.val, d.property⟩).mp hd))
    rw [Finset.sum_congr rfl ht]
    rw [ENNReal.toReal_sum (by intro d _; simp [d.property.ne'])]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hs := Finset.sum_subtype_of_mem (s := n.divisors) (p := (0 < ·))
      (fun d : ℕ => (d : ℝ)⁻¹) (fun _ hd => Nat.pos_of_mem_divisors hd)
    rw [hs, CountRowsSpec.divisorSum, Nat.cast_sum, Finset.sum_div]
    conv_rhs => rw [← Nat.sum_div_divisors n (fun d : ℕ => (d : ℝ) / n)]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']
    field_simp
  · intro d hd
    letI : NeZero d.val := ⟨d.property.ne'⟩
    have h := mt (hmem (⟨d.val, d.property⟩ : ℕ+)).mpr hd
    exact ite_eq_right (mt (dividesNat d.val n).mp h)

theorem integerIdentities : integerIdentitiesStatement := by
  intro n hn
  exact Prod.ext (primeIdentity n).symm
    (Prod.ext (logIdentity n hn).symm (ratioIdentity n hn).symm)

private theorem clopenDivides (d : ℕ) [NeZero d] :
    IsClopen {z | dividesValue d z} :=
  OrdinaryV89.ProfiniteInt.isClopen_residue_fiber d 0

private theorem measurableDivisorTerm (d : ℕ+) : Measurable (divisorTerm d) := by
  exact measurable_const.piecewise (clopenDivides d.val).1.measurableSet measurable_const

theorem measurableCorrections : measurableCorrectionsStatement := by
  have hv (p : Nat.Primes) := ComplexShiftLimits.measurableValuation p
  exact (Measurable.tsum fun p => (measurable_of_countable excess).comp (hv p)).prodMk
    ((Measurable.tsum fun p => (measurable_of_countable logExcess).comp (hv p)).prodMk
      (Measurable.ennreal_toReal (Measurable.tsum measurableDivisorTerm)))

private abbrev D (d : ℕ) [NeZero d] : Set ProfiniteInt := {z | dividesValue d z}

private theorem haarDivisibility (d : ℕ) [NeZero d] :
    haarValue (D d) = (d : ℝ≥0∞)⁻¹ := by
  simpa [D, dividesValue] using ResidueQuotient.affineClassMass d 0

private theorem squaresSummable :
    Summable (fun d : ℕ+ => ((d.val : ℝ)⁻¹)^2) := by
  simpa [one_div, inv_pow, Function.comp_def] using
    ((Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)).comp_injective
      (show Function.Injective (fun d : ℕ+ => d.val) from Subtype.val_injective))

private theorem allSquaresFinite : inverseSquareTail 0 ≠ ∞ := by
  have h (d : ℕ+) : ((d.val : ℝ≥0∞)⁻¹)^2 = ENNReal.ofReal (((d.val : ℝ)⁻¹)^2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  simp only [inverseSquareTail, PNat.pos, ite_true, h, ← ENNReal.ofReal_tsum_of_nonneg
    (fun d : ℕ+ => by positivity : ∀ d : ℕ+, 0 ≤ ((d.val : ℝ)⁻¹)^2) squaresSummable]
  exact ENNReal.ofReal_ne_top

private theorem termIntegral (μ : Measure ProfiniteInt) (d : ℕ+) :
    (∫⁻ z, divisorTerm d z ∂μ) = (d.val : ℝ≥0∞)⁻¹ * μ (D d.val) :=
  lintegral_indicator_const (clopenDivides d.val).1.measurableSet _

private theorem tailIntegral (μ : Measure ProfiniteInt) (y : ℕ) :
    (∫⁻ z, divisorRatioTail y z ∂μ) =
      ∑' d : ℕ+, if y < d.val then (d.val : ℝ≥0∞)⁻¹ * μ (D d.val) else 0 := by
  unfold divisorRatioTail DivisorCorrectionsSpec.divisorRatioTail
  rw [lintegral_tsum]
  · congr with d
    split <;> simp_all [termIntegral]
  · intro d
    split
    · exact (measurableDivisorTerm d).aemeasurable
    · exact measurable_const.aemeasurable

private theorem measureTail {μ : Measure ProfiniteInt} {C : ℝ≥0∞}
    (h : ∀ d : ℕ+, μ (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹) (y : ℕ) :
    (∫⁻ z, divisorRatioTail y z ∂μ) ≤ C * inverseSquareTail y := by
  rw [tailIntegral, inverseSquareTail, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro d
  split
  · calc
      _ ≤ (d.val : ℝ≥0∞)⁻¹ * (C * (d.val : ℝ≥0∞)⁻¹) :=
        mul_le_mul_of_nonneg_left (h d) zero_le
      _ = _ := by ring
  · simp

private def primePNat (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩

private theorem squareEvent {μ : Measure ProfiniteInt} {C : ℝ≥0∞}
    (h : ∀ d : ℕ+, μ (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹) (y : ℕ) :
    μ (largeSquares y) ≤ C * inverseSquareTail y := by
  let A (p : Nat.Primes) := if y < p.val then D (p.val ^ 2) else ∅
  have hA : largeSquares y = ⋃ p, A p := by
    ext z
    simp only [largeSquares, mem_setOf_eq, mem_iUnion]
    exact exists_congr fun p => by by_cases hp : y < p.val <;> simp [A, hp]
  rw [hA, inverseSquareTail, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le A).trans (le_trans (ENNReal.tsum_le_tsum ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := primePNat)
      (fun p q hpq => Subtype.ext (congrArg PNat.val hpq)) _))
  intro p
  by_cases hp : y < p.val
  · rw [show A p = D (p.val ^ 2) from ite_eq_left hp]
    change μ (D (p.val ^ 2)) ≤ C * (if y < p.val then ((p.val : ℝ≥0∞)⁻¹)^2 else 0)
    rw [ite_eq_left hp]
    have hh := h (primePNat p ^ 2)
    change μ (D (p.val ^ 2)) ≤ C * ((p.val ^ 2 : ℕ) : ℝ≥0∞)⁻¹ at hh
    simpa only [Nat.cast_pow, ENNReal.inv_pow] using hh
  · simp [A, hp]

private theorem haarIntegralTail (y : ℕ) :
    (∫⁻ z, divisorRatioTail y z ∂haarValue) = inverseSquareTail y := by
  simp only [tailIntegral, inverseSquareTail, haarDivisibility, pow_two]

private theorem haarSumIntegral :
    (∫⁻ z, ∑' d : ℕ+, divisorTerm d z ∂haarValue) = inverseSquareTail 0 := by
  simpa only [DivisorCorrectionsSpec.divisorRatioTail, PNat.pos, ite_true] using haarIntegralTail 0

private theorem valuation_ge_two {z : ProfiniteInt} (p : Nat.Primes)
    (h : 2 ≤ valuationValue p z) : dividesValue (p.val ^ 2) z := by
  apply (leExtendedValuationIffDivides p z 2).mp
  by_cases hz : z p = 0
  · rw [(valuationsAtZero p z hz).1]
    exact le_top
  · rw [extendedValuationOfNonzero p z hz]
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast h)

theorem haarSeries : haarSeriesStatement := by
  have hm : Measurable (fun z => ∑' d : ℕ+, divisorTerm d z) :=
    Measurable.tsum measurableDivisorTerm
  have hF : (∫⁻ z, ∑' d : ℕ+, divisorTerm d z ∂haarValue) ≠ ∞ :=
    haarSumIntegral.trans_ne allSquaresFinite
  have hfinite := ae_lt_top hm hF
  have hsq : (∑' p : Nat.Primes, haarValue (D (p.val ^ 2))) ≠ ∞ := by
    refine ne_top_of_le_ne_top allSquaresFinite (le_trans (ENNReal.tsum_le_tsum ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective (f := primePNat)
        (fun p q hpq => Subtype.ext (congrArg PNat.val hpq)) _))
    intro p
    simp [haarDivisibility, primePNat, p.property.pos, Nat.cast_pow, ENNReal.inv_pow]
  have hs : ∀ᵐ z ∂haarValue, seriesConverge z := by
    filter_upwards [ResidueQuotient.coordinatesNonzero, ae_finite_setOfPred_mem hsq,
      hfinite] with z hz hsqz hzfin
    refine ⟨hz, hsqz.subset ?_, hsqz.subset ?_, hzfin.ne⟩
    · intro p hp
      apply valuation_ge_two
      by_contra! h
      exact hp (by simp [excess, Nat.sub_eq_zero_of_le (by omega : valuationValue p z ≤ 1)])
    · intro p hp
      apply valuation_ge_two
      by_contra! h
      exact hp (ite_eq_right (not_le.mpr h))
  have he : ∀ᵐ z ∂haarValue, ENNReal.ofReal (divisorRatio z) = ∑' d : ℕ+, divisorTerm d z :=
    hfinite.mono fun z hz => ENNReal.ofReal_toReal hz.ne
  have hnonneg : ∀ᵐ z ∂haarValue, 0 ≤ divisorRatio z :=
    Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  refine ⟨hs, ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩, ?_⟩
  · exact (hasFiniteIntegral_toReal_iff (hfinite.mono fun _ h => h.ne)).mpr hF
  · rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm.ennreal_toReal.aestronglyMeasurable,
      lintegral_congr_ae he, haarSumIntegral, inverseSquareTail]
    simp only [PNat.pos, ite_true]
    rw [ENNReal.tsum_toReal_eq (by intro d; simp [d.ne_zero])]
    simp [ENNReal.toReal_pow, ENNReal.toReal_inv]

theorem classSeries : classSeriesStatement := by
  intro a b
  refine ⟨?_, haarSeries.2.1.restrict.smul_measure (ENNReal.natCast_ne_top _)⟩
  exact Measure.ae_smul_measure (ae_mono Measure.restrict_le_self haarSeries.1) _

private abbrev prefixLaw (N : ℕ+) : Measure ℕ := CoreSpec.uniformPrefix N.val N.pos

private def prefixHits (N : ℕ+) (A : Set ℕ) : Finset ℕ :=
  (Finset.Icc 1 N.val).filter (· ∈ A)

private theorem memPrefixHits {N : ℕ+} {A : Set ℕ} {n : ℕ} :
    n ∈ prefixHits N A ↔ n ∈ Finset.Icc 1 N.val ∧ n ∈ A := by
  unfold prefixHits
  exact Finset.mem_filter

private theorem prefixMass (N : ℕ+) (A : Set ℕ) :
    prefixLaw N A = ((prefixHits N A).card : ℝ≥0∞) * (N.val : ℝ≥0∞)⁻¹ := by
  have h : A ∩ Icc 1 N.val = ↑(prefixHits N A) := by
    ext n
    simp only [mem_inter_iff, mem_Icc, Finset.mem_coe, prefixHits, Finset.mem_filter, Finset.mem_Icc]
    tauto
  change ProbabilityTheory.uniformOn (Icc 1 N.val) A = _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply measurableSet_Icc,
    inter_comm, h, ← Finset.coe_Icc, Measure.count_apply_finset, Measure.count_apply_finset]
  simp [Nat.card_Icc, mul_comm]

private theorem affineStrict (s : ℚ) : StrictMono (fun n : ℕ => primitiveArgument s n) := by
  intro n m h
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr h)
    (Int.natCast_pos.mpr s.den_pos)) _

private theorem affineUpper (s : ℚ) (N : ℕ+) {n : ℕ} (hn : n ≤ N.val) :
    primitiveArgument s n ≤ ((s.den + s.num.natAbs) * N.val : ℕ) := by
  change (s.den : ℤ) * n + s.num ≤ _
  have h₁ : (s.den : ℤ) * n ≤ (s.den : ℤ) * N.val := by gcongr
  have h₂ : (s.num.natAbs : ℤ) ≤ (s.num.natAbs : ℤ) * N.val := by
    conv_lhs => rw [← mul_one (s.num.natAbs : ℤ)]
    gcongr
    exact Int.ofNat_le.mpr N.pos
  push_cast
  rw [add_mul]
  rw [← Int.natCast_natAbs]
  exact add_le_add h₁ ((Int.le_natAbs (a := s.num)).trans h₂)

private theorem affineDivisibility (s : ℚ) (N d : ℕ+) :
    positiveAffineSample s N (D d.val) ≤
      ((s.den + s.num.natAbs : ℕ) : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ := by
  rw [positiveAffineSample, Measure.map_apply (measurable_of_countable _)
    (clopenDivides d.val).1.measurableSet, Measure.restrict_apply (Set.to_countable _).measurableSet]
  let A : Set ℕ := {n | dividesValue d.val (diagonalValue (primitiveArgument s n))} ∩
    {n | 0 < primitiveArgument s n}
  change prefixLaw N A ≤ _
  let B := s.den + s.num.natAbs
  let q (n : ℕ) := (primitiveArgument s n).toNat / d.val
  have hh {n : ℕ} (hn : n ∈ prefixHits N A) :
      (primitiveArgument s n).toNat ≤ B * N.val ∧
        0 < (primitiveArgument s n).toNat ∧ d.val ∣ (primitiveArgument s n).toNat := by
    have hm := memPrefixHits.mp hn
    obtain ⟨hn, hd, hpos⟩ := hm
    change 0 < primitiveArgument s n at hpos
    change dividesValue d.val (diagonalValue (primitiveArgument s n)) at hd
    have hcast : ((primitiveArgument s n).toNat : ℤ) = primitiveArgument s n :=
      Int.toNat_of_nonneg hpos.le
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show ((primitiveArgument s n).toNat : ℤ) ≤ (B * N.val : ℕ) by
        rw [hcast]
        exact affineUpper s N (Finset.mem_Icc.mp hn).2)
    · exact_mod_cast (show (0 : ℤ) < (primitiveArgument s n).toNat by rwa [hcast])
    · rw [← hcast] at hd
      exact (dividesNat d.val _).mp hd
  have hcard : (prefixHits N A).card ≤ B * N.val / d.val := by
    refine (Finset.card_le_card_of_injOn q (t := Finset.Icc 1 (B * N.val / d.val)) ?_ ?_).trans_eq ?_
    · intro n hn
      obtain ⟨hupper, hpositive, hd⟩ := hh hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpositive hd) d.pos,
        Nat.div_le_div_right hupper⟩
    · intro n hn m hm he
      change (primitiveArgument s n).toNat / d.val = (primitiveArgument s m).toNat / d.val at he
      have he' := congrArg (d.val * ·) he
      rw [Nat.mul_div_cancel' (hh hn).2.2, Nat.mul_div_cancel' (hh hm).2.2] at he'
      apply (affineStrict s).injective
      have hn' : 0 ≤ primitiveArgument s n := by
        obtain ⟨_, hnpos, _⟩ := hh hn
        omega
      have hm' : 0 ≤ primitiveArgument s m := by
        obtain ⟨_, hmpos, _⟩ := hh hm
        omega
      have he'' : ((primitiveArgument s n).toNat : ℤ) =
          ((primitiveArgument s m).toNat : ℤ) := congrArg Int.ofNat he'
      rwa [Int.toNat_of_nonneg hn', Int.toNat_of_nonneg hm'] at he''
    · simp [Nat.card_Icc]
  have hdN : (d.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast d.ne_zero
  have hNN : (N.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast N.ne_zero
  rw [prefixMass]
  calc
    _ ≤ ((B * N.val : ℕ) : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ * (N.val : ℝ≥0∞)⁻¹ := by
      gcongr
      calc
        _ = ((prefixHits N A).card : ℝ≥0∞) * d.val * (d.val : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hdN (by simp), mul_one]
        _ ≤ _ := by
          gcongr
          exact_mod_cast (Nat.mul_le_mul_right d.val hcard).trans (Nat.div_mul_le_self _ _)
    _ = _ := by
      change ((B * N.val : ℕ) : ℝ≥0∞) * _ * _ = (B : ℝ≥0∞) * _
      rw [Nat.cast_mul, mul_right_comm ((B : ℝ≥0∞) * N.val), mul_assoc (B : ℝ≥0∞), ENNReal.mul_inv_cancel hNN (by simp), mul_one]

private theorem continuousPrimitiveResidue (s : ℚ) : Continuous (primitiveResidue s) := by
  change Continuous (fun z : ProfiniteInt => (s.den : ProfiniteInt) * z + diagonalValue s.num)
  fun_prop

private theorem primitiveResidueMap (s : ℚ) :
    letI : NeZero s.den := ⟨s.den_ne_zero⟩
    Measure.map (primitiveResidue s) haarValue =
      (s.den : ℝ≥0∞) • haarValue.restrict {z | residueValue s.den z = (s.num : ZMod s.den)} := by
  letI : NeZero s.den := ⟨s.den_ne_zero⟩
  exact ResidueQuotient.affinePushforward s.den s.num

private theorem limitDivisibility (s : ℚ) (d : ℕ+) :
    Measure.map (primitiveResidue s) haarValue (D d.val) ≤
      (s.den : ℝ≥0∞) * (d.val : ℝ≥0∞)⁻¹ := by
  rw [primitiveResidueMap, Measure.smul_apply, smul_eq_mul, ← haarDivisibility d.val]
  exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self _) zero_le

theorem tailBounds : tailBoundsStatement := by
  intro s
  let C : ℝ≥0 := ((s.den + s.num.natAbs : ℕ) : ℝ≥0)
  refine ⟨C, fun y N => ?_⟩
  have hA (d : ℕ+) : positiveAffineSample s N (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹ := by
    simpa [C] using affineDivisibility s N d
  have hL (d : ℕ+) : Measure.map (primitiveResidue s) haarValue (D d.val) ≤
      C * (d.val : ℝ≥0∞)⁻¹ := by
    refine (limitDivisibility s d).trans ?_
    simp only [C, ENNReal.coe_natCast]
    gcongr
    exact Nat.le_add_right _ _
  exact ⟨squareEvent hA y, squareEvent hL y, measureTail hA y, measureTail hL y⟩

theorem initialArguments : initialArgumentsStatement := by
  intro s N
  rw [prefixMass, ENNReal.div_eq_inv_mul, mul_comm ((N.val : ℝ≥0∞)⁻¹)]
  gcongr
  refine (Finset.card_le_card (s := prefixHits N _) (t := Finset.Icc 1 s.num.natAbs) ?_).trans_eq ?_
  · intro n hn
    obtain ⟨hn, h⟩ := memPrefixHits.mp hn
    change (s.den : ℤ) * n + s.num ≤ 0 at h
    have h₁ : (n : ℤ) ≤ (s.den : ℤ) * n := by
      conv_lhs => rw [← one_mul (n : ℤ)]
      gcongr
      exact Int.ofNat_le.mpr s.den_pos
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by
      exact_mod_cast (show (n : ℤ) ≤ (s.num.natAbs : ℤ) by
        linarith [show -s.num ≤ (s.num.natAbs : ℤ) by simpa using (Int.le_natAbs (a := -s.num))])⟩
  · simp [Nat.card_Icc]

private def divisorsThrough (m : ℕ) : Finset ℕ+ :=
  (Finset.range (m + 1)).subtype (0 < ·)

private def primesThrough (m : ℕ) : Finset Nat.Primes :=
  (Finset.range (m + 1)).subtype Nat.Prime

private theorem memDivisorsThrough (m : ℕ) (_hm : 0 < m) (d : ℕ+) :
    d ∈ divisorsThrough m ↔ d.val ≤ m := by
  change (⟨d.val, d.pos⟩ : {d : ℕ // 0 < d}) ∈ (Finset.range (m + 1)).subtype (0 < ·) ↔ _
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem memPrimesThrough (m : ℕ) (p : Nat.Primes) :
    p ∈ primesThrough m ↔ p.val ≤ m := by
  change (⟨p.val, p.property⟩ : {p // Nat.Prime p}) ∈ (Finset.range (m + 1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem tailTendsto : Tendsto inverseSquareTail atTop (𝓝 0) := by
  let f (d : ℕ+) := ((d.val : ℝ≥0∞)⁻¹)^2
  have hf : (∑' d, f d) ≠ ∞ := by
    simpa only [inverseSquareTail, PNat.pos, ite_true] using allSquaresFinite
  have ht : Tendsto divisorsThrough atTop atTop := by
    apply tendsto_atTop.mpr
    intro D
    filter_upwards [eventually_ge_atTop (max 1 (D.sup PNat.val))] with m hm
    intro d hd
    exact (memDivisorsThrough m (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left _ _).trans hm)) d).mpr ((Finset.le_sup hd).trans ((le_max_right _ _).trans hm))
  refine ((ENNReal.tendsto_tsum_compl_atTop_zero hf).comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  change (∑' d : ↥((divisorsThrough m : Set ℕ+)ᶜ), f d.val) = _
  rw [tsum_subtype ((divisorsThrough m : Set ℕ+)ᶜ) f]
  unfold inverseSquareTail
  exact tsum_congr fun d => by
    by_cases h : d.val ≤ m
    · have hd := (memDivisorsThrough m hm d).mpr h
      simp [Set.indicator_of_notMem, f, hd, not_lt.mpr h]
    · have hd := mt (memDivisorsThrough m hm d).mp h
      simp [Set.indicator_of_mem, f, hd, lt_of_not_ge h]

open ComplexShiftLimits.CorrectionLimitSpec (cappedValuation)

private def finiteCorrections (m : ℕ) (z : ProfiniteInt) : ℝ × ℝ × ℝ :=
  (∑ p ∈ primesThrough m, excess (cappedValuation p (m + 2) z),
    ∑ p ∈ primesThrough m, logExcess (cappedValuation p (m + 2) z),
    ∑ d ∈ divisorsThrough m, (divisorTerm d z).toReal)

private theorem continuousFiniteCorrections (m : ℕ) : Continuous (finiteCorrections m) := by
  have hc (g : ℕ → ℝ) (p : Nat.Primes) :
      Continuous (fun z => g (cappedValuation p (m + 2) z)) := by
    obtain ⟨F, hF⟩ := ComplexShiftLimits.CorrectionLimit.cappedValuationReading p (m + 2)
    simp_rw [← hF]
    exact (continuous_of_discreteTopology (f := g ∘ F)).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue (p.val ^ (m + 2)))
  have hd (d : ℕ+) : Continuous (fun z => (divisorTerm d z).toReal) := by
    change Continuous (fun z => (if dividesValue d.val z then (d.val : ℝ≥0∞)⁻¹ else 0).toReal)
    simp only [apply_ite, ENNReal.toReal_zero]
    change Continuous (Set.piecewise (D d.val) (fun _ => ((d.val : ℝ≥0∞)⁻¹).toReal) (fun _ => 0))
    exact continuous_piecewise (by rw [(clopenDivides d.val).frontier_eq]; simp)
      continuousOn_const continuousOn_const
  exact (continuous_finsetSum _ fun p _ => hc excess p).prodMk
    ((continuous_finsetSum _ fun p _ => hc logExcess p).prodMk
      (continuous_finsetSum _ fun d _ => hd d))

private def highPowers (m : ℕ) : Set ProfiniteInt :=
  ⋃ p : Nat.Primes, D (p.val ^ (m + 2))

private theorem notHighValuation {m : ℕ} {z : ProfiniteInt}
    (hz : z ∉ highPowers m) (p : Nat.Primes) :
    cappedValuation p (m + 2) z = valuationValue p z := by
  unfold cappedValuation
  apply ite_eq_right
  intro hp
  exact hz (mem_iUnion.mpr ⟨p, (leExtendedValuationIffDivides p z _).mp hp⟩)

private theorem measurableTail (m : ℕ) : Measurable (divisorRatioTail m) := by
  apply Measurable.tsum
  intro d
  by_cases hd : m < d.val
  · simpa only [DivisorCorrectionsSpec.divisorRatioTail, ite_eq_left hd] using measurableDivisorTerm d
  · simpa only [DivisorCorrectionsSpec.divisorRatioTail, ite_eq_right hd] using
      (measurable_const : Measurable (fun _ : ProfiniteInt => (0 : ℝ≥0∞)))

private theorem distanceFinite {m : ℕ} (hm : 0 < m) {z : ProfiniteInt}
    (hs : z ∉ largeSquares m) (hh : z ∉ highPowers m)
    (hfinite : (∑' d : ℕ+, divisorTerm d z) ≠ ∞) :
    dist (residueCorrections z) (finiteCorrections m z) = (divisorRatioTail m z).toReal := by
  have hval (p : Nat.Primes) (hp : p ∉ primesThrough m) : valuationValue p z < 2 := by
    by_contra! h
    exact hs ⟨p, lt_of_not_ge (mt (memPrimesThrough m p).mpr hp), valuation_ge_two p h⟩
  have h₁ : primeCorrection z = (finiteCorrections m z).1 := by
    unfold primeCorrection DivisorCorrectionsSpec.primeCorrection
    rw [tsum_eq_sum (s := primesThrough m)]
    · simp only [finiteCorrections, notHighValuation hh]
    · intro p hp
      have hle : valuationValue p z ≤ 1 := by have := hval p hp; omega
      simp [excess, Nat.sub_eq_zero_of_le hle]
  have h₂ : logDivisorCorrection z = (finiteCorrections m z).2.1 := by
    unfold logDivisorCorrection DivisorCorrectionsSpec.logDivisorCorrection
    rw [tsum_eq_sum (s := primesThrough m)]
    · simp only [finiteCorrections, notHighValuation hh]
    · exact fun p hp => ite_eq_right (not_le.mpr (hval p hp))
  have hsplit :
      (∑ d ∈ divisorsThrough m, divisorTerm d z) + divisorRatioTail m z =
        ∑' d : ℕ+, divisorTerm d z := by
    have he := ENNReal.sum_add_tsum_compl (divisorsThrough m) (fun d => divisorTerm d z)
    rw [tsum_subtype ((divisorsThrough m : Set ℕ+)ᶜ) (fun d => divisorTerm d z)] at he
    rw [← he]
    congr 1
    unfold divisorRatioTail DivisorCorrectionsSpec.divisorRatioTail
    exact tsum_congr fun d => by
      by_cases hd : m < d.val
      · simp [hd, Set.indicator_of_mem, memDivisorsThrough m hm d, not_le.mpr hd]
      · simp [hd, Set.indicator_of_notMem, memDivisorsThrough m hm d, le_of_not_gt hd]
  have h₃ : divisorRatio z = (finiteCorrections m z).2.2 + (divisorRatioTail m z).toReal := by
    unfold divisorRatio DivisorCorrectionsSpec.divisorRatio
    rw [← hsplit, ENNReal.toReal_add, ENNReal.toReal_sum]
    · rfl
    · intro d _
      by_cases hd : dividesValue d.val z <;> simp [divisorTerm, hd, d.ne_zero]
    · rw [← hsplit, ENNReal.add_ne_top] at hfinite
      exact hfinite.1
    · rw [← hsplit, ENNReal.add_ne_top] at hfinite
      exact hfinite.2
  simp only [residueCorrections, DivisorCorrectionsSpec.residueCorrections, Prod.dist_eq]
  rw [show DivisorCorrectionsSpec.primeCorrection z = _ from h₁,
    show DivisorCorrectionsSpec.logDivisorCorrection z = _ from h₂,
    show DivisorCorrectionsSpec.divisorRatio z = _ from h₃]
  simp [abs_of_nonneg ENNReal.toReal_nonneg]

private def approximationBound (C : ℝ≥0∞) (ε : ℝ) (m : ℕ) : ℝ≥0∞ :=
  (C * inverseSquareTail m + C * (2 : ℝ≥0∞)⁻¹ ^ m * inverseSquareTail 0) +
    (C * inverseSquareTail m) / ENNReal.ofReal ε

private theorem approximationBoundTendsto {C : ℝ≥0∞} (hC : C ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : Tendsto (approximationBound C ε) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m => C * inverseSquareTail m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul tailTendsto (Or.inr hC)
  have h₂ : Tendsto (fun m : ℕ => (2 : ℝ≥0∞)⁻¹ ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have h₃ : Tendsto (fun m : ℕ => C * (2 : ℝ≥0∞)⁻¹ ^ m * inverseSquareTail 0)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h₂ (Or.inr hC))
      (Or.inr allSquaresFinite)
  have h₄ : Tendsto (fun m => (C * inverseSquareTail m) / ENNReal.ofReal ε) atTop (𝓝 0) := by
    simp only [ENNReal.div_eq_inv_mul]
    simpa using ENNReal.Tendsto.const_mul h₁ (Or.inr (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr hε)))
  unfold approximationBound
  simpa only [add_zero] using (h₁.add h₃).add h₄

private theorem highPowersBound {μ : Measure ProfiniteInt} {C : ℝ≥0∞}
    (h : ∀ d : ℕ+, μ (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹) (m : ℕ) :
    μ (highPowers m) ≤ C * (2 : ℝ≥0∞)⁻¹ ^ m * inverseSquareTail 0 := by
  unfold highPowers inverseSquareTail
  rw [← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (f := primePNat)
      (fun p q hpq => Subtype.ext (congrArg PNat.val hpq)) _))
  intro p
  change μ (D (p.val ^ (m + 2))) ≤ C * ((2 : ℝ≥0∞)⁻¹ ^ m) *
    (if 0 < p.val then (p.val : ℝ≥0∞)⁻¹ ^ 2 else 0)
  have hh := h (primePNat p ^ (m + 2))
  change μ (D (p.val ^ (m + 2))) ≤ C * ((p.val ^ (m + 2) : ℕ) : ℝ≥0∞)⁻¹ at hh
  refine hh.trans ?_
  rw [ite_eq_left p.property.pos, Nat.cast_pow, pow_add, ENNReal.mul_inv (Or.inr (by simp))
    (Or.inl (by simp)), ENNReal.inv_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [← ENNReal.inv_pow (a := (p.val : ℝ≥0∞)) (n := 2)]
  apply mul_le_mul_of_nonneg_right _ zero_le
  have hp : (2 : ℝ≥0∞) ≤ (p.val : ℝ≥0∞) := by exact_mod_cast p.property.two_le
  exact pow_le_pow_left' (ENNReal.inv_le_inv.mpr hp) _

private theorem approximationError {μ : Measure ProfiniteInt} {C : ℝ≥0∞}
    (h : ∀ d : ℕ+, μ (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹)
    (hfin : ∀ᵐ z ∂μ, (∑' d : ℕ+, divisorTerm d z) ≠ ∞)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    μ {z | ε < dist (residueCorrections z) (finiteCorrections m z)} ≤
      approximationBound C ε m := by
  have hsub : {z | ε < dist (residueCorrections z) (finiteCorrections m z)} ≤ᵐ[μ]
      (largeSquares m ∪ highPowers m) ∪ {z | ENNReal.ofReal ε ≤ divisorRatioTail m z} := by
    filter_upwards [hfin] with z hz hdist
    by_cases hbad : z ∈ largeSquares m ∪ highPowers m
    · exact Or.inl hbad
    · have hs : z ∉ largeSquares m := fun ha => hbad (Or.inl ha)
      have hh : z ∉ highPowers m := fun ha => hbad (Or.inr ha)
      have he := distanceFinite hm hs hh hz
      refine Or.inr ?_
      change ENNReal.ofReal ε ≤ divisorRatioTail m z
      have ht : ε ≤ (divisorRatioTail m z).toReal := le_of_lt (he ▸ hdist)
      exact (ENNReal.ofReal_le_ofReal ht).trans ENNReal.ofReal_toReal_le
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (measure_union_le _ _).trans (add_le_add (squareEvent h m) (highPowersBound h m))
  · exact (meas_ge_le_lintegral_div (measurableTail m).aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top).trans (by gcongr; exact measureTail h m)

private theorem finiteUnderBound {μ : Measure ProfiniteInt} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ d : ℕ+, μ (D d.val) ≤ C * (d.val : ℝ≥0∞)⁻¹) :
    ∀ᵐ z ∂μ, (∑' d : ℕ+, divisorTerm d z) ≠ ∞ := by
  have hf : (∫⁻ z, divisorRatioTail 0 z ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC allSquaresFinite) (measureTail h 0)
  simpa only [divisorRatioTail, DivisorCorrectionsSpec.divisorRatioTail, PNat.pos,
    ite_true, lt_top_iff_ne_top] using ae_lt_top (measurableTail 0) hf

private theorem finiteSample (s : ℚ) (N : ℕ+) :
    ∀ᵐ z ∂positiveAffineSample s N, (∑' d : ℕ+, divisorTerm d z) ≠ ∞ :=
  finiteUnderBound (by simp) (affineDivisibility s N)

private theorem affineCorrectionPositive (default : ℚ → ℝ × ℝ × ℝ) (s : ℚ) (n : ℕ)
    (h : 0 < primitiveArgument s n) :
    affineCorrections default s n = residueCorrections (diagonalValue (primitiveArgument s n)) := by
  unfold affineCorrections DivisorCorrectionsSpec.affineCorrections CoreSpec.signedExtension
  change (if 0 < primitiveArgument s n then integerCorrections (primitiveArgument s n).toNat
    else default s) = _
  rw [ite_eq_left h]
  have he := integerIdentities (primitiveArgument s n).toNat (by omega)
  rw [Int.toNat_of_nonneg h.le] at he
  exact he

private theorem positiveAffineMass (s : ℚ) (N : ℕ+) {A : Set ProfiniteInt}
    (hA : MeasurableSet A) :
    positiveAffineSample s N A =
      prefixLaw N ({n | diagonalValue (primitiveArgument s n) ∈ A} ∩
        {n | 0 < primitiveArgument s n}) := by
  rw [positiveAffineSample, Measure.map_apply (measurable_of_countable _) hA,
    Measure.restrict_apply (Set.to_countable _).measurableSet]
  rfl

private theorem measurableDistFinite (m : ℕ) :
    Measurable fun z => dist (residueCorrections z) (finiteCorrections m z) :=
  measurableCorrections.dist (continuousFiniteCorrections m).measurable

theorem tightCorrections : tightCorrectionsStatement := by
  intro default s ε hε
  let C : ℝ≥0∞ := ((s.den + s.num.natAbs : ℕ) : ℝ≥0∞)
  obtain ⟨m, hm, hb⟩ : ∃ m : ℕ, 0 < m ∧ approximationBound C 1 m < ε := by
    have ht := approximationBoundTendsto (C := C) (by simp [C]) (ε := 1) one_pos
    exact ((ht.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists.imp
      (fun _ h => ⟨h.2, h.1⟩)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z, ‖finiteCorrections m z‖ ≤ B := by
    have hcomp := isCompact_univ.image (continuousFiniteCorrections m).norm
    obtain ⟨B, hB⟩ := hcomp.bddAbove
    exact ⟨B, fun z => hB ⟨z, trivial, rfl⟩⟩
  refine ⟨max ‖default s‖ (B + 1), fun N => ?_⟩
  let A : Set ProfiniteInt := {z | 1 < dist (residueCorrections z) (finiteCorrections m z)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurableDistFinite m)
  have hmon : {n | max ‖default s‖ (B + 1) < ‖affineCorrections default s n‖} ⊆
      {n | diagonalValue (primitiveArgument s n) ∈ A} ∩ {n | 0 < primitiveArgument s n} := by
    intro n hn
    change max ‖default s‖ (B + 1) < ‖affineCorrections default s n‖ at hn
    have hp : 0 < primitiveArgument s n := by
      by_contra hd
      have hb : affineCorrections default s n = default s := ite_eq_right hd
      rw [hb] at hn
      exact (not_lt_of_ge (le_max_left _ _)) hn
    refine ⟨?_, hp⟩
    rw [affineCorrectionPositive default s n hp] at hn
    change 1 < dist (residueCorrections _) (finiteCorrections m _)
    rw [dist_eq_norm]
    have ht := norm_le_norm_sub_add (residueCorrections (diagonalValue (primitiveArgument s n)))
      (finiteCorrections m (diagonalValue (primitiveArgument s n)))
    linarith [hB (diagonalValue (primitiveArgument s n)),
      (le_max_right ‖default s‖ (B + 1)).trans_lt hn]
  refine lt_of_le_of_lt ((measure_mono hmon).trans ?_) hb
  rw [← positiveAffineMass s N hA]
  exact approximationError (affineDivisibility s N) (finiteSample s N) hm one_pos

private theorem affineCorrectionError (default : ℚ → ℝ × ℝ × ℝ) (s : ℚ) (N : ℕ+)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    prefixLaw N {n | ε < dist (affineCorrections default s n)
      (finiteCorrections m (diagonalValue (primitiveArgument s n)))} ≤
      approximationBound ((s.den + s.num.natAbs : ℕ) : ℝ≥0∞) ε m +
        (s.num.natAbs : ℝ≥0∞) / N.val := by
  let A : Set ProfiniteInt := {z | ε < dist (residueCorrections z) (finiteCorrections m z)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurableDistFinite m)
  have hsub : {n | ε < dist (affineCorrections default s n)
      (finiteCorrections m (diagonalValue (primitiveArgument s n)))} ⊆
      ({n | diagonalValue (primitiveArgument s n) ∈ A} ∩ {n | 0 < primitiveArgument s n}) ∪
      {n | primitiveArgument s n ≤ 0} := by
    intro n hn
    by_cases hp : 0 < primitiveArgument s n
    · refine Or.inl ⟨?_, hp⟩
      change ε < dist (affineCorrections default s n)
        (finiteCorrections m (diagonalValue (primitiveArgument s n))) at hn
      rw [affineCorrectionPositive default s n hp] at hn
      exact hn
    · exact Or.inr (not_lt.mp hp)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ (initialArguments s N)))
  rw [← positiveAffineMass s N hA]
  exact approximationError (affineDivisibility s N) (finiteSample s N) hm hε

private theorem limitCorrectionError (s : ℚ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    haarValue {z | ε < dist (residueCorrections (primitiveResidue s z))
      (finiteCorrections m (primitiveResidue s z))} ≤ approximationBound (s.den : ℝ≥0∞) ε m := by
  let A : Set ProfiniteInt := {z | ε < dist (residueCorrections z) (finiteCorrections m z)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurableDistFinite m)
  change haarValue (primitiveResidue s ⁻¹' A) ≤ _
  rw [← Measure.map_apply (continuousPrimitiveResidue s).measurable hA]
  exact approximationError (limitDivisibility s) (finiteUnderBound (by simp) (limitDivisibility s)) hm hε

private theorem residueAffineInteger (s : ℚ) (n : ℕ) :
    primitiveResidue s (diagonalValue n) = diagonalValue (primitiveArgument s n) := by
  change s.den • (n : ProfiniteInt) + (s.num : ProfiniteInt) =
    (((s.den : ℤ) * n + s.num : ℤ) : ProfiniteInt)
  simp [nsmul_eq_mul]

private theorem probMapMap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : ProbabilityMeasure α) {f : α → β} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem distWindowProbability {M Ω ι : Type*} [MetricSpace M] [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) (a : Ω → M) (b c : Ω → ι → ℝ × ℝ × ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P {x | ε < dist (a x, b x) (a x, c x)} ≤
      ∑ i, P {x | ε < dist (b x i) (c x i)} := by
  refine (measure_mono (t := ⋃ i, {x | ε < dist (b x i) (c x i)}) ?_).trans (measure_iUnion_fintype_le P _)
  intro x hx
  apply mem_iUnion.mpr
  by_contra! h
  have h' : dist (b x) (c x) ≤ ε := (dist_pi_le_iff hε.le).mpr (fun i => le_of_not_gt (h i))
  change ε < dist (a x, b x) (a x, c x) at hx
  exact (not_lt_of_ge (max_le hε.le h')) (by simpa only [Prod.dist_eq, dist_self] using hx)

private theorem jointFiniteCorrections {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [PolishSpace E] {ι : Type*} [Fintype ι] (positions : ι → ℚ)
    (default : ℚ → ℝ × ℝ × ℝ) (N : ℕ → ℕ+) (μ : ℕ → ProbabilityMeasure (ℕ × E))
    (ν : ProbabilityMeasure (ProfiniteInt × E))
    (hN : Tendsto (fun k => (N k).val) atTop atTop)
    (hμ : ∀ k, (μ k).map Prod.fst = CoreSpec.uniformPrefix (N k).val (N k).pos)
    (hν : ν.map Prod.fst = (⟨haarValue, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))
    (hweak : Tendsto (fun k => (μ k).map (fun x => (diagonalValue x.1, x.2))) atTop (𝓝 ν)) :
    Tendsto (fun k => (μ k).map
      (fun x => ((diagonalValue x.1, x.2), fun i => affineCorrections default (positions i) x.1)))
      atTop (𝓝 (ν.map
        (fun x => (x, fun i => residueCorrections (primitiveResidue (positions i) x.1))))) := by
  letI := TopologicalSpace.completelyMetrizableMetric (ProfiniteInt × E)
  let M := ProfiniteInt × E
  let S := M × (ι → ℝ × ℝ × ℝ)
  let base (x : ℕ × E) : M := (diagonalValue x.1, x.2)
  let X (x : ℕ × E) : S := (base x, fun i => affineCorrections default (positions i) x.1)
  let G (x : M) : S := (x, fun i => residueCorrections (primitiveResidue (positions i) x.1))
  let F (m : ℕ) (x : M) : S :=
    (x, fun i => finiteCorrections m (primitiveResidue (positions i) x.1))
  have hb : Measurable base := ((measurable_of_countable (fun n : ℕ => diagonalValue n)).comp measurable_fst).prodMk measurable_snd
  have hX : Measurable X := hb.prodMk (Measurable.of_eval fun i =>
    (measurable_of_countable (fun n : ℕ => affineCorrections default (positions i) n)).comp measurable_fst)
  have hG : Measurable G := measurable_id.prodMk (Measurable.of_eval fun i =>
    measurableCorrections.comp ((continuousPrimitiveResidue _).measurable.comp measurable_fst))
  have hF (m : ℕ) : Continuous (F m) := continuous_id.prodMk (continuous_pi fun i =>
    (continuousFiniteCorrections m).comp ((continuousPrimitiveResidue _).comp continuous_fst))
  have hmap (k : ℕ) (A : Set ℕ) :
      (μ k : Measure (ℕ × E)) (Prod.fst ⁻¹' A) = prefixLaw (N k) A := by
    rw [← (μ k).map_apply' measurable_fst.aemeasurable (Set.to_countable A).measurableSet, hμ k]
  have hmapν (A : Set ProfiniteInt) (hA : MeasurableSet A) :
      (ν : Measure M) (Prod.fst ⁻¹' A) = haarValue A := by
    rw [← ν.map_apply' measurable_fst.aemeasurable hA, hν]
    rfl
  have hη : Tendsto (fun m => ν.map (F m)) atTop (𝓝 (ν.map G)) := by
    apply ProbabilityFoundations.Ch06.weak_limit_of_perturbation
      (fun _ => (ν : Measure M)) (fun m => F m) (fun _ => G)
      (fun m => (hF m).measurable) (fun _ => hG) (ν.map G)
    · intro m
      exact (hF m).measurable.dist hG
    · exact tendsto_const_nhds
    · intro ε hε
      have ht : Tendsto (fun m => ∑ i, approximationBound ((positions i).den : ℝ≥0∞) ε m)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ =>
          approximationBoundTendsto (by simp : ((positions i).den : ℝ≥0∞) ≠ ∞) hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      refine (distWindowProbability (ν : Measure M) id
        (fun x i => finiteCorrections m (primitiveResidue (positions i) x.1))
        (fun x i => residueCorrections (primitiveResidue (positions i) x.1)) hε).trans
          (Finset.sum_le_sum fun i _ => ?_)
      let A := {z | ε < dist (residueCorrections (primitiveResidue (positions i) z))
        (finiteCorrections m (primitiveResidue (positions i) z))}
      have hA : MeasurableSet A := measurableSet_lt measurable_const
        ((measurableDistFinite m).comp (continuousPrimitiveResidue _).measurable)
      simp only [dist_comm (finiteCorrections m _)]
      change (ν : Measure M) (Prod.fst ⁻¹' A) ≤ _
      rw [hmapν A hA]
      exact limitCorrectionError _ hm hε
  change Tendsto (fun k => (μ k).map X) atTop (𝓝 (ν.map G))
  refine ProbabilityFoundations.Ch06.converging_together
    (fun _ k => (μ k : Measure (ℕ × E))) (fun _ _ => X) (fun m _ => F m ∘ base)
    (fun _ _ => hX) (fun m _ => (hF m).measurable.comp hb)
    (fun k => (μ k).map X) (fun m => ν.map (F m)) (ν.map G)
    (fun _ _ => rfl) (fun m _ => hX.dist ((hF m).measurable.comp hb)) ?_ hη ?_
  · intro m
    change Tendsto (fun k => (μ k).map (F m ∘ base)) atTop (𝓝 (ν.map (F m)))
    have ht : Tendsto (fun k => (μ k).map base) atTop (𝓝 ν) := hweak
    simpa only [probMapMap _ hb (hF m).measurable] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht (hF m)
  · intro ε hε
    let C (i : ι) : ℝ≥0∞ := ((positions i).den + (positions i).num.natAbs : ℕ)
    let B (m : ℕ) := ∑ i, approximationBound (C i) ε m
    let I (k : ℕ) := ∑ i : ι, ((positions i).num.natAbs : ℝ≥0∞) / (N k).val
    have hB : Tendsto B atTop (𝓝 0) := by
      simpa [B, C] using tendsto_finsetSum Finset.univ fun i _ =>
        approximationBoundTendsto (by simp [C] : C i ≠ ∞) hε
    have hI : Tendsto I atTop (𝓝 0) := by
      unfold I
      simp only [ENNReal.div_eq_inv_mul]
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_inv_nat_nhds_zero.comp hN)
          (Or.inr (ENNReal.natCast_ne_top (positions i).num.natAbs))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hmass (k : ℕ) : (μ k : Measure (ℕ × E)) {x | ε < dist (X x) ((F m ∘ base) x)} ≤
        B m + I k := by
      refine (distWindowProbability (μ k : Measure (ℕ × E)) base
        (fun x i => affineCorrections default (positions i) x.1)
        (fun x i => finiteCorrections m (primitiveResidue (positions i) (diagonalValue x.1)))
        hε).trans ?_
      unfold B I
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [show {x : ℕ × E | ε < dist (affineCorrections default (positions i) x.1)
          (finiteCorrections m (primitiveResidue (positions i) (diagonalValue x.1)))} =
          Prod.fst ⁻¹' {n | ε < dist (affineCorrections default (positions i) n)
            (finiteCorrections m (diagonalValue (primitiveArgument (positions i) n)))} by
          ext x
          simp [residueAffineInteger]]
      rw [hmap]
      exact affineCorrectionError default (positions i) (N k) hm hε
    exact (limsup_le_limsup (Eventually.of_forall hmass)).trans_eq
      ((tendsto_const_nhds.add hI).limsup_eq.trans (add_zero _))

private theorem prefixResidueConvergence (N : ℕ → ℕ+)
    (hN : Tendsto (fun k => (N k).val) atTop atTop) :
    Tendsto (fun k => (CoreSpec.uniformPrefix (N k).val (N k).pos).map
      (fun n => diagonalValue n)) atTop
      (𝓝 (⟨haarValue, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)) := by
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ResidueLimits.residuePosition N hN) continuous_fst
  have hlim : residuePositionLawValue.map Prod.fst =
      (⟨haarValue, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) := by
    apply Subtype.ext
    change Measure.map Prod.fst (haarValue.prod positionMeasureValue) = haarValue
    haveI : IsProbabilityMeasure positionMeasureValue := positionMeasureProbability
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap (k : ℕ) :
      ((CoreSpec.uniformPrefix (N k).val (N k).pos).map
        (fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / (N k).val))).map Prod.fst =
        (CoreSpec.uniformPrefix (N k).val (N k).pos).map (fun n => diagonalValue n) :=
    probMapMap _ (measurable_of_countable _) measurable_fst
  simpa only [hlim, hmap] using ht

theorem jointCorrections : jointCorrectionsStatement := by
  intro E _ _ _ _ default N μ ν hN hμ hweak
  have hν : ν.map Prod.fst = (⟨haarValue, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hweak continuous_fst
    have hmap (k : ℕ) :
        ((μ k).map (fun x => (diagonalValue x.1, x.2))).map Prod.fst =
          (CoreSpec.uniformPrefix (N k).val (N k).pos).map (fun n => diagonalValue n) := by
      have hb : Measurable (fun x : ℕ × E => (diagonalValue x.1, x.2)) :=
        ((measurable_of_countable (fun n : ℕ => diagonalValue n)).comp
          measurable_fst).prodMk measurable_snd
      rw [probMapMap _ hb measurable_fst, ← hμ k,
        probMapMap _ measurable_fst (measurable_of_countable (fun n : ℕ => diagonalValue n))]
      rfl
    exact tendsto_nhds_unique (by simpa only [hmap] using ht) (prefixResidueConvergence N hN)
  let M := ProfiniteInt × E
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (ProfiniteInt × E))
  letI : PolishSpace M := inferInstanceAs (PolishSpace (ProfiniteInt × E))
  letI : BorelSpace M := inferInstanceAs (BorelSpace (ProfiniteInt × E))
  let encode (x : M × (ℚ → ℝ × ℝ × ℝ)) (s : ℚ) := (x.1, x.2 s)
  let decode (y : ℚ → M × (ℝ × ℝ × ℝ)) : M × (ℚ → ℝ × ℝ × ℝ) :=
    ((y 0).1, fun s => (y s).2)
  have he : Continuous encode := continuous_pi fun s =>
    continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
  have hd : Continuous decode := ((continuous_apply (0 : ℚ)).fst).prodMk
    (continuous_pi fun s => (continuous_apply s).snd)
  let X (x : ℕ × E) : M × (ℚ → ℝ × ℝ × ℝ) :=
    ((diagonalValue x.1, x.2), fun s => affineCorrections default s x.1)
  let G (x : M) : M × (ℚ → ℝ × ℝ × ℝ) :=
    (x, fun s => residueCorrections (primitiveResidue s x.1))
  have hX : Measurable X :=
    (((measurable_of_countable (fun n : ℕ => diagonalValue n)).comp measurable_fst).prodMk measurable_snd).prodMk
      (Measurable.of_eval fun s => (measurable_of_countable (affineCorrections default s)).comp measurable_fst)
  have hG : Measurable G := measurable_id.prodMk (Measurable.of_eval fun s =>
    measurableCorrections.comp ((continuousPrimitiveResidue s).measurable.comp measurable_fst))
  letI : OpensMeasurableSpace (ℚ → M × (ℝ × ℝ × ℝ)) :=
    @Pi.opensMeasurableSpace ℚ (fun _ => M × (ℝ × ℝ × ℝ)) inferInstance
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance)
  have hp : Tendsto (fun n => ((μ n).map X).map encode) atTop (𝓝 ((ν.map G).map encode)) := by
    apply (ComplexShiftLimits.WindowConvergence.weakConverges_product_iff
      (E := fun _ : ℚ => M × (ℝ × ℝ × ℝ)) _ _).mpr
    intro H
    let pack (x : M × (H → ℝ × ℝ × ℝ)) (s : H) := (x.1, x.2 s)
    have hc : Continuous pack := continuous_pi fun s =>
      continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
    have h := jointFiniteCorrections (fun s : H => s.val) default N μ ν hN hμ hν hweak
    let project (x : M × (ℚ → ℝ × ℝ × ℝ)) := (x.1, H.restrict x.2)
    have hproject : Continuous project :=
      continuous_fst.prodMk ((Finset.continuous_restrict H).comp continuous_snd)
    have h' : Tendsto (fun n => (μ n).map (project ∘ X)) atTop (𝓝 (ν.map (project ∘ G))) := h
    have hcomp : pack ∘ project = H.restrict ∘ encode := rfl
    simpa only [probMapMap _ hX he.measurable, probMapMap _ hG he.measurable,
      probMapMap _ (he.measurable.comp hX) (Finset.measurable_restrict H),
      probMapMap _ (he.measurable.comp hG) (Finset.measurable_restrict H),
      probMapMap _ (hproject.measurable.comp hX) hc.measurable,
      probMapMap _ (hproject.measurable.comp hG) hc.measurable,
      ← Function.comp_assoc, hcomp] using
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h' hc)
  have hdecode (P : ProbabilityMeasure (M × (ℚ → ℝ × ℝ × ℝ))) :
      (P.map encode).map decode = P := by
    rw [probMapMap _ he.measurable hd.measurable, show decode ∘ encode = id from rfl]
    exact Subtype.ext Measure.map_id
  change Tendsto (fun n => (μ n).map X) atTop (𝓝 (ν.map G))
  simpa only [hdecode] using (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hd)

end
end ArithmeticShiftLaws
