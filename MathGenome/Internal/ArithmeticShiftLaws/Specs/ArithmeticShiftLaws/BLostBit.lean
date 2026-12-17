import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLostBit
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArithmeticShiftLaws.BLostBitSpecs

open BPrefixModelSpecs (cutoffValue prefixDataValue scaleCutoffValue uniformPrefixValue)
open OrdinaryV89.CodingLostBitSpec
open Specs.OrdinaryV89.ApSampling (fairBit)

/-- The prefix construction with fair bits on which the multiplier discards
`omega a` coordinates. The prefix data carries the measurable shift and all
the affine relations. The dilation law holds and every `a > 1` loses invertibility. -/
def modelStatement : Prop :=
  ∃ P : prefixDataValue Sample,
    P.u = time ∧ P.z = residue ∧ P.M = prefixLaw ∧
    (P.S : Sample → Sample) = shift ∧ P.D = dilate ∧
    (∀ a, P.phase a = zeroPhase a) ∧
    OrdinaryV89.CodingRawSpec.raw P = raw ∧
    (∀ a t, Measure.map (P.D a) (P.M t) =
      cond (P.M (scaleCutoffValue a t)) (P.phase a)) ∧
    @Measurable Sample Bool P.invariant inferInstance firstBit ∧
    ∀ a : ℕ+, 1 < a.val → IsEmpty (P.DilationInverse a)

def omegaMulStatement : Prop :=
  ∀ a b : ℕ+, omega (a * b) = omega a + omega b

def omegaPrimeStatement : Prop :=
  ∀ p : ℕ+, Nat.Prime p.val → omega p = 1

/-- The fair-bit stream is independent of both base coordinates at each prefix. -/
def productPrefixStatement : Prop :=
  ∀ t : cutoffValue,
    Measure.map (fun x : Sample => ((time x, residue x), x.2)) (prefixLaw t) =
      ((uniformPrefixValue t).prod ResidueSpecs.haarValue).prod
        (Measure.infinitePi fun _ : ℕ => fairBit)

def rawPrefixStatement : Prop :=
  ∀ t : cutoffValue, raw.restrict (cutoff t) = ENNReal.ofReal t.val • prefixLaw t

def rawDilationStatement : Prop :=
  ∀ a : ℕ+, Measure.map (dilate a) raw = raw.restrict (zeroPhase a)

def prefixDilationStatement : Prop :=
  ∀ (a : ℕ+) (t : cutoffValue), Measure.map (dilate a) (prefixLaw t) =
    cond (prefixLaw (scaleCutoffValue a t)) (zeroPhase a)

def firstBitInvariantStatement : Prop :=
  ∀ P : prefixDataValue Sample, (P.S : Sample → Sample) = shift →
    @Measurable Sample Bool P.invariant inferInstance firstBit

def firstBitFairStatement : Prop :=
  ∀ t : cutoffValue, Measure.map firstBit (prefixLaw t) = fairBit

def firstBitIndependentStatement : Prop :=
  ∀ (a : ℕ+) (t : cutoffValue), 1 < a.val → IndepFun firstBit (dilate a) (prefixLaw t)

/-- The first bit cannot be recovered even by a decoder measurable for the
completion of the image law. -/
def noRecoveryStatement : Prop :=
  ∀ (a : ℕ+) (t : cutoffValue), 1 < a.val →
    ¬ ∃ g : Sample → Bool,
      AEMeasurable g (Measure.map (dilate a) (prefixLaw t)) ∧
      firstBit =ᵐ[prefixLaw t] g ∘ dilate a

def noPrimeInverseStatement : Prop :=
  ∀ P : prefixDataValue Sample, P.M = prefixLaw → P.D = dilate →
    ∀ p : ℕ+, Nat.Prime p.val → IsEmpty (P.DilationInverse p)

end ArithmeticShiftLaws.BLostBitSpecs
