import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLostBit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.Companion.LostBitSpec

open OrdinaryV89
open OrdinaryV89.CodingModelSpec (PrefixData Cutoff scaleCutoff uniformPrefix)
open OrdinaryV89.CodingLostBitSpec

/-- Prefix data on positive times, profinite residues and a sequence of fair bits,
with the dilation change of law and the raw product measure, and with the first
bit in the completed invariant field. Every multiplier above one lacks an inverse. -/
def modelStatement : Prop :=
  ∃ P : PrefixData Sample,
    P.u = time ∧ P.z = residue ∧ P.M = prefixLaw ∧
    (P.S : Sample → Sample) = shift ∧ P.D = dilate ∧
    (∀ a, P.phase a = zeroPhase a) ∧
    CodingRawSpec.raw P = raw ∧
    (∀ a t, Measure.map (P.D a) (P.M t) =
      cond (P.M (scaleCutoff a t)) (P.phase a)) ∧
    @Measurable Sample Bool P.invariant inferInstance firstBit ∧
    ∀ a : ℕ+, 1 < a.val → IsEmpty (P.DilationInverse a)

def productPrefixStatement : Prop :=
  ∀ t : Cutoff,
    Measure.map (fun x : Sample => ((time x, residue x), x.2)) (prefixLaw t) =
      ((uniformPrefix t).prod ProfiniteInt.haar).prod bitLaw

def rawPrefixStatement : Prop :=
  ∀ t : Cutoff, raw.restrict (cutoff t) = ENNReal.ofReal t.val • prefixLaw t

def rawDilationStatement : Prop :=
  ∀ a : ℕ+, Measure.map (dilate a) raw = raw.restrict (zeroPhase a)

def prefixDilationStatement : Prop :=
  ∀ (a : ℕ+) (t : Cutoff), Measure.map (dilate a) (prefixLaw t) =
    cond (prefixLaw (scaleCutoff a t)) (zeroPhase a)

def firstBitInvariantStatement : Prop :=
  ∀ P : PrefixData Sample, (P.S : Sample → Sample) = shift →
    @Measurable Sample Bool P.invariant inferInstance firstBit

def firstBitFairStatement : Prop :=
  ∀ t : Cutoff, Measure.map firstBit (prefixLaw t) = Specs.OrdinaryV89.ApSampling.fairBit

def lostBitStatement : Prop :=
  ∀ a : ℕ+, 1 < a.val → ∀ t : Cutoff, IndepFun firstBit (dilate a) (prefixLaw t)

/-- Even a decoder measurable for the completion of the image law cannot recover the bit. -/
def noRecoveryStatement : Prop :=
  ∀ a : ℕ+, 1 < a.val → ∀ t : Cutoff,
    ¬ ∃ g : Sample → Bool,
      AEMeasurable g (Measure.map (dilate a) (prefixLaw t)) ∧
      firstBit =ᵐ[prefixLaw t] g ∘ dilate a

def noInverseStatement : Prop :=
  ∀ P : PrefixData Sample, P.M = prefixLaw → P.D = dilate →
    ∀ a : ℕ+, 1 < a.val → IsEmpty (P.DilationInverse a)

def noPrimeInverseStatement : Prop :=
  ∀ P : PrefixData Sample, P.M = prefixLaw → P.D = dilate →
    ∀ p : ℕ+, Nat.Prime p.val → IsEmpty (P.DilationInverse p)

end ComplexShiftLimits.Companion.LostBitSpec
