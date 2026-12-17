import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Quotient
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLastLayer

namespace ComplexShiftLimits.SignAmbiguitySpec

open MeasureTheory
open CosetTestSpec ResidueSpec ShiftSpec ComplexModelSpec ComplexAsMaskSpec
open FiniteTestNecessitySpec ErgodicComponents.Specs

noncomputable section

def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

def evenErasure : Set Nat.Primes := {twoPrime}

def modFourCharacter : ModelCharacter where
  level := 4
  character := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  primitive := by
    apply (OrdinaryV89.ApLastLayer.primitiveIffLastLayer (p := 2) (e := 2)
      Nat.prime_two (by decide) _).2
    refine ⟨1, ?_⟩
    change ((-1 : ℤ) : ℂ) ≠ 1
    norm_num

def trivialCharacter : ModelCharacter :=
  ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

def translationFlipsStatement : Prop :=
  ∀ x : ZMod 4, IsUnit x →
    modFourCharacter.character (x + (2 : ZMod 4)) = -modFourCharacter.character x

def signTestStatement : Prop :=
  ∀ w : Phase,
    comparisonModulus evenErasure 0 modFourCharacter modFourCharacter = 4 ∧
    comparisonPhases evenErasure 0 modFourCharacter modFourCharacter w w = {1, -1} ∧
    ambiguityOrder evenErasure 0 modFourCharacter w = 2

def pureMaskTestStatement : Prop :=
  ∀ w : Phase,
    comparisonPhases evenErasure 0 trivialCharacter trivialCharacter w w = {1} ∧
    ambiguityOrder evenErasure 0 trivialCharacter w = 1

/-- The exponent specializes the observable invariant field in the source model. -/
def DegreeZeroInvariant (χ : ModelCharacter) (m : ℕ) : Prop :=
  ∀ (a : RadialSpec.RadialLogWeights evenErasure) (ℓ : ℝ) (p : PhaseModelSpec.PhaseModelData),
    IsAdmissibleComplexModel (.nonzero evenErasure a ℓ p) →
    ∀ w s ν, sourceData p = some (χ, w, s, ν) → s.degree = 0 →
    ∀ r : Positive, r.val = PhaseModelSpec.phaseModelRootOrder p →
    let μ := radialLiftJoint evenErasure a ℓ χ w r ν s
    ∃ g : Path ℂ → Circle, Measurable g ∧
      (fun x => x.1 ^ m) =ᵐ[μ] (fun x => g x.2.2) ∧
      GeneratesInvariant (complexModelLaw (.nonzero evenErasure a ℓ p) : Measure (Path ℂ))
        shift g

def invariantSquareStatement : Prop := DegreeZeroInvariant modFourCharacter 2

def pureMaskInvariantStatement : Prop := DegreeZeroInvariant trivialCharacter 1

/-- The fixed branch with zero frequency and centre one has constant leading phase one. -/
def constantTopStatement : Prop :=
  ∀ (a : RadialSpec.RadialLogWeights evenErasure) (ℓ : ℝ) (w : Phase) (r : Positive),
    let μ := radialLiftJoint evenErasure a ℓ modFourCharacter w r fixedNoise (.fixed 0 1)
    ambiguityOrder evenErasure 0 modFourCharacter w = 2 ∧
    (∀ᵐ x ∂μ, x.1 = 1) ∧
    ∀ n : ℤ, ∃ g : Path ℂ → Circle, Measurable g ∧
      (fun x => x.1 ^ n) =ᵐ[μ] (fun x => g x.2.2)

/-- Unit live radius, no prime phase correction, and fixed top equal to one. -/
def constantExampleAdmissibleStatement : Prop :=
  IsAdmissibleComplexModel
    (.nonzero evenErasure (fun _ => 0) 0 (.fixed 1 modFourCharacter 1 0 1))

end
end ComplexShiftLimits.SignAmbiguitySpec
