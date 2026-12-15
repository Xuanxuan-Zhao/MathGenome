import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSampling

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingLostBitSpec

noncomputable section

abbrev Positive := Ioi (0 : ℝ)
abbrev Bits := ℕ → Bool
abbrev Sample := (Positive × ProfiniteInt) × Bits

def time (x : Sample) : ℝ := x.1.1.val
def residue (x : Sample) : ProfiniteInt := x.1.2
def firstBit (x : Sample) : Bool := x.2 0

/-- The probability law of independent fair bits. -/
def bitLaw : Measure Bits :=
  Measure.infinitePi fun _ : ℕ => Specs.OrdinaryV89.ApSampling.fairBit

/-- Lebesgue measure on the positive real coordinate. -/
def rawTime : Measure Positive := Measure.comap Subtype.val volume

def raw : Measure Sample := (rawTime.prod ProfiniteInt.haar).prod bitLaw

def cutoff (t : CodingModelSpec.Cutoff) : Set Sample := {x | time x ≤ t.val}

def prefixLaw (t : CodingModelSpec.Cutoff) : Measure Sample := cond raw (cutoff t)

def shift (x : Sample) : Sample := ((x.1.1, x.1.2 + 1), x.2)

/-- The number of prime factors counted with multiplicity. -/
def omega (a : ℕ+) : ℕ := a.val.primeFactorsList.length

def scaleTime (a : ℕ+) (u : Positive) : Positive :=
  ⟨(a.val : ℝ) * u.val, mul_pos (Nat.cast_pos.mpr a.property) (show 0 < u.val from u.property)⟩

def tail (k : ℕ) (w : Bits) : Bits := fun i => w (i + k)

def dilate (a : ℕ+) (x : Sample) : Sample :=
  ((scaleTime a x.1.1, (a.val : ProfiniteInt) * x.1.2), tail (omega a) x.2)

def zeroPhase (a : ℕ+) : Set Sample :=
  haveI : NeZero a.val := ⟨a.property.ne'⟩
  {x | ProfiniteInt.Divides a.val (residue x)}

def modelStatement : Prop :=
  ∃ P : CodingModelSpec.PrefixData Sample,
    P.u = time ∧ P.z = residue ∧ P.M = prefixLaw ∧
    (P.S : Sample → Sample) = shift ∧ P.D = dilate ∧
    ∀ a, P.phase a = zeroPhase a

def productPrefixStatement : Prop :=
  ∀ t : CodingModelSpec.Cutoff,
    Measure.map (fun x : Sample => ((time x, residue x), x.2)) (prefixLaw t) =
      ((CodingModelSpec.uniformPrefix t).prod ProfiniteInt.haar).prod bitLaw

def prefixDilationStatement : Prop :=
  ∀ a t, Measure.map (dilate a) (prefixLaw t) =
    cond (prefixLaw (CodingModelSpec.scaleCutoff a t)) (zeroPhase a)

def rawPrefixStatement : Prop :=
  ∀ t, raw.restrict (cutoff t) = ENNReal.ofReal t.val • prefixLaw t

def rawDilationStatement : Prop :=
  ∀ a, Measure.map (dilate a) raw = raw.restrict (zeroPhase a)

def lostBitStatement : Prop :=
  ∀ a : ℕ+, 1 < a.val → ∀ t, IndepFun firstBit (dilate a) (prefixLaw t)

/-- Even a measurable decoder of the first bit alone cannot succeed almost surely. -/
def noRecoveryStatement : Prop :=
  ∀ a : ℕ+, 1 < a.val → ∀ t,
    ¬ ∃ g : Sample → Bool, Measurable g ∧ firstBit =ᵐ[prefixLaw t] g ∘ dilate a

def noInverseStatement : Prop :=
  ∀ P : CodingModelSpec.PrefixData Sample, P.M = prefixLaw → P.D = dilate →
    ∀ a : ℕ+, 1 < a.val → IsEmpty (P.DilationInverse a)

end
end OrdinaryV89.CodingLostBitSpec
