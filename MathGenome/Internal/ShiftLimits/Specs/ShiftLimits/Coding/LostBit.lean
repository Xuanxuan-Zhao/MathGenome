import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLostBit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ShiftLimits.Coding.LostBitSpec

open OrdinaryV89 CodingLostBitSpec CodingModelSpec

noncomputable section

/-- The extended model satisfies the prefix and dilation laws, with the first bit in the
completed invariant field and with no dilation inverse for any multiplier greater than one. -/
def modelStatement : Prop :=
  ∃ P : PrefixData Sample,
    P.u = time ∧ P.z = residue ∧ P.M = prefixLaw ∧
    (P.S : Sample → Sample) = shift ∧ P.D = dilate ∧
    (∀ a, P.phase a = zeroPhase a) ∧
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
  ∀ (a : ℕ+), 1 < a.val → ∀ t : Cutoff, IndepFun firstBit (dilate a) (prefixLaw t)

/-- The obstruction includes decoders measurable for the completion of the image law. -/
def noRecoveryStatement : Prop :=
  ∀ (a : ℕ+), 1 < a.val → ∀ t : Cutoff,
    ¬ ∃ g : Sample → Bool,
      AEMeasurable g (Measure.map (dilate a) (prefixLaw t)) ∧
      firstBit =ᵐ[prefixLaw t] g ∘ dilate a

def noInverseStatement : Prop :=
  ∀ P : PrefixData Sample, P.M = prefixLaw → P.D = dilate →
    ∀ a : ℕ+, 1 < a.val → IsEmpty (P.DilationInverse a)

end
end ShiftLimits.Coding.LostBitSpec
