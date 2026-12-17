import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArithmeticShiftLaws

noncomputable section

abbrev countSampleSet := CountModelSpec.countSampleSet
abbrev countSampleLaw := CountModelSpec.countSampleLaw
abbrev countTruncationLevel := CountModelSpec.countTruncationLevel
abbrev primitiveDeterminant := CountModelSpec.primitiveDeterminant
abbrev IsGoodCountPrime := CountModelSpec.IsGoodCountPrime
abbrev retainedCountPrimes := CountModelSpec.retainedCountPrimes
abbrev primitivePrimeHit := CountModelSpec.primitivePrimeHit
abbrev countPrimeContribution := CountModelSpec.countPrimeContribution
abbrev PrimeResidues := CountModelSpec.PrimeResidues
abbrev uniformPrimeResidue := CountModelSpec.uniformPrimeResidue
abbrev independentPrimeResidues := CountModelSpec.independentPrimeResidues
abbrev modelPrimeHit := CountModelSpec.modelPrimeHit
abbrev modelPrimeContribution := CountModelSpec.modelPrimeContribution
abbrev truncatedCountSum := CountModelSpec.truncatedCountSum
abbrev modelTruncatedCountSum := CountModelSpec.modelTruncatedCountSum
abbrev modelPoissonPrimeCount := CountModelSpec.modelPoissonPrimeCount

theorem countSampleLaw_singleton : CountModelSpec.countSampleLaw_singletonStatement := by
  intro N q r I h n
  unfold CountModelSpec.countSampleLaw
  erw [dite_eq_left h]
  by_cases hn : n ∈ CountModelSpec.countSampleSet N q r I
  · rw [ite_eq_left hn]
    exact Measure.uniformOfFinset_apply_singleton_of_mem hn
  · rw [ite_eq_right hn]
    exact Measure.uniformOfFinset_apply_singleton_of_notMem hn

theorem uniformPrimeResidue_singleton :
    CountModelSpec.uniformPrimeResidue_singletonStatement := by
  intro p r
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  change Measure.uniformOfFinset Finset.univ {r} = (p.val : ℝ≥0∞)⁻¹
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ r),
    Finset.card_univ, ZMod.card]

theorem independentPrimeResidues_eval :
    CountModelSpec.independentPrimeResidues_evalStatement := by
  intro p
  exact Measure.infinitePi_map_eval (fun j => (uniformPrimeResidue j).toMeasure) p

theorem independentPrimeResidues_independent :
    CountModelSpec.independentPrimeResidues_independentStatement := by
  exact iIndepFun_infinitePi (P := fun p => (uniformPrimeResidue p).toMeasure)
    (X := fun _ r => r) (fun _ => measurable_id)

theorem mem_countSampleSet {N n : ℕ} {q : ℕ+} {r : ZMod q.val} {I : Set ℝ} :
    n ∈ countSampleSet N q r I ↔
      (1 ≤ n ∧ n ≤ N) ∧ (n : ZMod q.val) = r ∧ (n : ℝ) / N ∈ I := by
  classical
  unfold countSampleSet CountModelSpec.countSampleSet
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_retainedCountPrimes {N : ℕ} {q : ℕ+} {S : Finset ℚ} {omitBand : Option ℝ}
    {p : Nat.Primes} :
    p ∈ retainedCountPrimes N q S omitBand ↔
      (p.val : ℝ) ≤ countTruncationLevel N ∧ IsGoodCountPrime S q p ∧
      (match omitBand with
        | none => True
        | some θ => p.val ∉ CountRowsSpec.poissonPrimeBand θ N) := by
  classical
  change {n : ℕ // Nat.Prime n} at p
  unfold retainedCountPrimes CountModelSpec.retainedCountPrimes
  erw [Finset.mem_filter, Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨Nat.le_floor h.1, h⟩⟩

/-- The hit at a model coordinate is the zero test for the primitive affine polynomial
in that coordinate's residue ring. -/
theorem modelPrimeHit_eq (s : ℚ) (p : Nat.Primes) (R : PrimeResidues) :
    modelPrimeHit s p R =
      if (↑(ScaleReadingsSpec.primitiveSlope s : ℕ) : ZMod p.val) * R p +
          (ScaleReadingsSpec.primitiveIntercept s : ZMod p.val) = 0 then 1 else 0 := by
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  unfold modelPrimeHit CountModelSpec.modelPrimeHit CountModelSpec.primitivePrimeHit
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, ScaleReadingsSpec.primitiveArgument,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]

end

end ArithmeticShiftLaws
