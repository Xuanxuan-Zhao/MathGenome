import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Families
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.AveragedWeights

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.FamilySamplingSpec

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingFamiliesSpec CodingFamilySamplingSpec CodingRowErrorSpec CodingSameSpec

noncomputable section

universe u v

/-- On the adopted code sequence the block primes eventually avoid every
level and test row step, uniformly over the table. -/
def blockPrimeCoprimeStatement : Prop := CodingFamilySamplingSpec.coprimeStatement.{u}

/-- The expected absolute sampling deviation with the actual descended decoder.
The optional second family, if present, is distinct from the first. -/
def decodedRowSamplingStatement : Prop := ShiftLimits.Coding.FamiliesSpec.DecodedRowSampling.{u,v}

/-- The sampling deviation for the absolute difference of two decoders whose
samples agree on the row background. The weight uses the first sample's phase. -/
def pairedRowSamplingStatement : Prop := CodingFamilySamplingSpec.pairStatement.{u,v}

/-- The bound's factor tends to zero on the prescribed block lengths. -/
def rateTendsToZeroStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ length : ℕ → ℕ+,
    Tendsto (fun j => (length j).val) atTop atTop →
    Tendsto (fun j => rate κ (length j).val) atTop (𝓝 0)

/-- The second moment is taken under Haar after averaging the weights over
tables, both for one family and for a predecessor family times the next subset. -/
def secondMomentStatement : Prop :=
  ShiftLimits.Coding.AveragedWeightsSpec.secondMomentStatement

/-- The second moment after including the original block weight. -/
def separatedMomentStatement : Prop :=
  ShiftLimits.Coding.AveragedWeightsSpec.separatedMomentStatement.{u}

/-- The table and row expectation of weighted decoding error. Each integrand
uses one sample for both its divisibility weights and its decoding error, at
the long prefix determined by that table. Only the extra weight's support
must be checked against the row step. -/
def sameSampleStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
      ∃ C : ℝ, 0 < C ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
          {length : ℕ → ℕ+} (O : Observable P) (data : ∀ j, Block P (length j)),
          absoluteCode O data κ → ∀ᶠ j : ℕ in atTop,
            ∀ (w : ExtraWeight κ) (r : RowChoice κ E),
              (∀ (a : Table κ (length j).val) (x : r.Draw B a) q,
                q ∈ w.support B a → q.val.Coprime (r.step B a x)) →
              tableAverage (fun a : Table κ (length j).val =>
                let p := positiveNat (scale a)
                ∑ x, r.mass B a x *
                  (∫ y, rowWeightedError (data j) p (positiveNat (r.step B a x)) O
                    (w.eval B a) y ∂P.M (scaleCutoff p (data j).T))) ≤
                C * Real.sqrt (absoluteError (data j) O)

end

end ComplexShiftLimits.Companion.FamilySamplingSpec
