import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ProjectedWindows

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.Companion.MarkedRowDescentSpec

open OrdinaryV89 (K ProfiniteInt IntegerSequence)
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position conjugateAt)
open ArrayProjectionSpec (shiftedProjectedReading shiftedReading)
open CubeWindowsSpec (cubesValue blockGowersValue)
open TwoScaleDataSpec (AdmissibleB smallPrimes Sample law)

noncomputable section

/-- The normalized mixed cube mean with just its base marked. The address `a`
is the start of the block, and `G` is indexed relative to that start. -/
def markedMean {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
    (j : Fin k) (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) (G : IntegerSequence) : ℂ := by
  classical
  letI : NeZero r.val := ⟨r.property.ne'⟩
  exact (∑ c ∈ cubesValue k P.val,
    if ProfiniteInt.Divides r.val (A.prefixModel.z y + (a : ProfiniteInt) + (c.1 : ProfiniteInt))
    then (r.val : ℂ) * ∏ ω : CubeVertex k,
      if ω = ∅ then shiftedProjectedReading e A j ((a : ℤ) + c.1) y
      else conjugateAt ω (G (position c.1 c.2 ω))
    else 0) / ((cubesValue k P.val).card : ℂ)

abbrev markedMeanType := type_of% @markedMean

/-- The finite marked-block estimate used in the companion's band bound.
The word may depend on the full sample and on independent auxiliary randomness. -/
def expectedMarkedBoundStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
      {Aux : Type} [MeasurableSpace Aux] (ν : Measure Aux) [IsProbabilityMeasure ν]
      (B : ℕ) (P J : ℕ+) (r : Nat.Primes) (b : Fin J.val),
      ∀ hB : AdmissibleB B, r ∈ smallPrimes B P →
      ∀ (m : ℕ), 1 ≤ m → 4 * m ≤ B →
      ∀ G : Sample k Aux → IntegerSequence,
        (∀ i, AEMeasurable (fun x => G x i) (law A P ν)) →
        (∀ᵐ x ∂law A P ν, ∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G x i‖ ≤ 1) →
        let j : Fin k := ⟨0, by omega⟩
        (∫ x, ‖markedMean e A j P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1 (G x)‖
            ∂law A P ν) ≤
          C₁ * (4 * A.prefixModel.toPrefixData.expectation
            ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
            (fun y => blockGowersValue k m (fun i => shiftedReading e A j i y)) +
            C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)

end

end ComplexShiftLimits.Companion.MarkedRowDescentSpec
