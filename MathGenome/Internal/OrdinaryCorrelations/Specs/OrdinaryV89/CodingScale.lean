import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw

open MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.CodingScaleSpec

open CodingModelSpec CodingRawSpec CodingObservableSpec

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω]

/-- Multiplication of a positive cutoff by the change of units. -/
def scaledCutoff (c : ℝ) (hc : 0 < c) (t : Cutoff) : Cutoff :=
  ⟨c * t.val, mul_pos hc t.property⟩

/-- The change of units on the same sample space, including transport of the
observable and its prescribed signs. -/
structure Rescales (P Q : PrefixModel Ω) (c : ℝ) (hc : 0 < c) : Prop where
  prefix_law : ∀ t, Q.M t = P.M (scaledCutoff c hc t)
  coordinate : Q.u = (fun x => P.u x / c)
  residue : Q.z = P.z
  shift : Q.S = P.S
  dilation : Q.D = P.D
  phase : ∀ a, Q.toPrefixData.phase a = P.toPrefixData.phase a
  inverse_map : ∀ a, inverse Q.toPrefixData a (Q.dilationInverse a) =
    inverse P.toPrefixData a (P.dilationInverse a)
  raw_measure : raw Q.toPrefixData = ENNReal.ofReal c⁻¹ • raw P.toPrefixData
  ae_reference : ae Q.toPrefixData.reference = ae P.toPrefixData.reference
  completed : Q.toPrefixData.completedSpace = P.toPrefixData.completedSpace
  invariant : Q.toPrefixData.invariant = P.toPrefixData.invariant
  low_prime : ∀ R, Q.toPrefixData.lowPrimeInformation R = P.toPrefixData.lowPrimeInformation R
  observable : ∀ O : Observable P, ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
    (∀ i, letter O' i = letter O i) ∧ (∀ n, word O' n = word O n)

def rescaleStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω) (c : ℝ) (hc : 0 < c),
    ∃ Q : PrefixModel Ω, Rescales P Q c hc ∧ Q.M (integerCutoff 0) = P.M ⟨c, hc⟩

end
end OrdinaryV89.CodingScaleSpec
