import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredShort
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRowDescent

open MeasureTheory
open scoped BigOperators

namespace ShiftLimits.CentredDescentSpec

open OrdinaryV89 (IntegerSequence cubes ProfiniteInt)
open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB Sample law smallPrimes)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (conjugateAt position)
open VaryingRecordsSpec (Model)
open CentredProjectionSpec (removePhase)

noncomputable section

/-- The normalized cube sum on a block starting at `a`. Only its base is marked.
`G` uses positions relative to the block and supplies all the nonempty vertices. -/
def markedMean {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ)
    (P r : ℕ+) (a : ℕ) (y : PositiveRecord k) (G : IntegerSequence)
    (unphase : Bool := false) : ℂ := by
  classical
  letI : NeZero r.val := ⟨r.property.ne'⟩
  let j : Fin k := ⟨0, by omega⟩
  exact (∑ c ∈ cubes k P.val,
    if ProfiniteInt.Divides r.val (A.prefixModel.z y + (a : ProfiniteInt) + (c.1 : ProfiniteInt))
    then (r.val : ℂ) * ∏ ω : CubeVertex k,
      if ω = ∅ then
        removePhase unphase j (shiftAt A ((a : ℤ) + c.1) y)
          (CentredSpec.projectedReading A μ j (shiftAt A ((a : ℤ) + c.1) y))
      else conjugateAt ω (G (position c.1 c.2 ω))
    else 0) / ((cubes k P.val).card : ℂ)

def markedMeanType := type_of% @markedMean

/-- Uniform expected marked-corner estimate with the same short-window centre. -/
def expectedMarkedBoundStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (A : Model k hk) (μ : ℂ), ‖μ‖ ≤ 1 →
      ∀ {Aux : Type} [MeasurableSpace Aux] (ν : Measure Aux) [IsProbabilityMeasure ν]
        (B : ℕ) (P : ℕ+) (r : Nat.Primes) (a : ℕ) (hB : AdmissibleB B),
        r ∈ smallPrimes B P →
        ∀ (m : ℕ), 0 < m → 4 * m ≤ B →
        ∀ (G : Sample k Aux → IntegerSequence),
          (∀ i, AEMeasurable (fun x => G x i) (law A P ν)) →
          (∀ᵐ x ∂law A P ν, ∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G x i‖ ≤ 1) →
          ∀ unphase : Bool,
            (∫ x, ‖markedMean A μ P ⟨r.val, r.property.pos⟩ a x.1 (G x) unphase‖
              ∂law A P ν) ≤
              C₁ * (4 * CentredSpec.shortNormMean A μ B hB m +
                C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)

end
end ShiftLimits.CentredDescentSpec
