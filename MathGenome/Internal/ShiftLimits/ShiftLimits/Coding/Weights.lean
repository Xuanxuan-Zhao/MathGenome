import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Weights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingZeroEntropy

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.Coding.Weights

open OrdinaryV89
open CodingWeightSpec

universe u

theorem weight_properties : WeightsSpec.weightPropertiesStatement := by
  intro P π w
  exact ⟨CodingBounds.nonnegative π w, CodingWeight.measurable_weight π w,
    (CodingBounds.integral_weight π w).1, (CodingBounds.integral_weight π w).2,
    CodingBounds.second_moment π w⟩

theorem dilation : WeightsSpec.dilationStatement := CodingBounds.dilation

theorem product : WeightsSpec.productStatement := CodingBounds.product

theorem single_divisor : WeightsSpec.singleDivisorStatement := by
  classical
  intro e
  let : NeZero (e : ℕ) := ⟨e.ne_zero⟩
  let P := (e.val.primeFactors.attach).image ProfiniteInt.primeIndex
  let π : DivisorLaw :=
    ⟨Finsupp.single e 1, fun a => by by_cases h : a = e <;> simp [h], by simp⟩
  let w : Cutoff P := ⟨fun _ => 1, measurable_const, fun _ => by simp, fun _ _ _ => rfl⟩
  have hprimes : π.usesPrimes P := by
    intro a ha p hp
    have hae : a = e := by simpa [π] using ha
    subst a
    exact Finset.mem_image.mpr
      ⟨⟨p.val, p.property.mem_primeFactors hp e.ne_zero⟩, Finset.mem_attach _ _, rfl⟩
  have hweight (z : ProfiniteInt) :
      weight π w z = (ApDivisionSpec.zeroClass (e : ℕ)).indicator
        (fun _ => ((e : ℕ) : ℝ)) z := by
    by_cases hz : ProfiniteInt.Divides (e : ℕ) z <;>
      simp [weight, π, w, ApDivisionSpec.zeroClass, Set.indicator, hz]
  have hmass := ApDivision.mass (e : ℕ)
  refine ⟨P, π, w, rfl, hprimes, fun _ => rfl, hweight, hmass, ?_⟩
  have hdensity : (fun z => ENNReal.ofReal (weight π w z)) =
      (ApDivisionSpec.zeroClass (e : ℕ)).indicator (fun _ => ((e : ℕ) : ℝ≥0∞)) := by
    funext z
    rw [hweight]
    by_cases hz : z ∈ ApDivisionSpec.zeroClass (e : ℕ) <;> simp [hz]
  rw [hdensity, withDensity_indicator (ApDivision.image (e : ℕ)).2.2.2.1.measurableSet,
    withDensity_const, ProbabilityTheory.cond, hmass, inv_inv]

theorem letter_properties : WeightsSpec.letterPropertiesStatement.{u} :=
  CodingObservable.letter_properties

theorem full_word_seeds : WeightsSpec.fullWordSeedsStatement.{u} :=
  CodingZeroEntropy.fullWordSeeds

theorem has_seeds_of_sublinear_entropy : WeightsSpec.hasSeedsOfSublinearEntropyStatement.{u} :=
  CodingZeroEntropy.hasSeeds_of_sublinearEntropy

end ShiftLimits.Coding.Weights
