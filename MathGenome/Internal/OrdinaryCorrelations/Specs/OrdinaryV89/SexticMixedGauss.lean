import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveSymbols

namespace OrdinaryV89.SexticMixedGauss.Spec

open LocalUniformity.Eisenstein
open SexticSieveSymbols.Spec (HasPrimitiveCharacter)
open scoped BigOperators

noncomputable section

abbrev normalizedTransformType := NonzeroIdeal → (Integer → ℂ) → Integer → ℂ

/-- The normalized sum with the positive phase at frequency h. Quotient.out
provides representatives for the residue classes. -/
def normalizedTransformValue : normalizedTransformType := fun I f h =>
  (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
    ∑ᶠ x : Integer ⧸ I.val, f (Quotient.out x) *
      residuePhase I (x * Ideal.Quotient.mk I.val h)

abbrev gaussType := NonzeroIdeal → (Integer → ℂ) → ℂ

def gaussValue : gaussType := fun I f => normalizedTransformValue I f 1

/-- A product of characters on coprime moduli, with the cross factor
evaluated on the multiplicatively normalized generators. -/
def crtStatement : Prop :=
  ∀ (B C K : NonzeroIdeal) (f g : Integer → ℂ),
    B.val ⊔ C.val = ⊤ → K.val = B.val * C.val →
    (∃ A : MulChar (Integer ⧸ B.val) ℂ, ∀ x, A (Ideal.Quotient.mk B.val x) = f x) →
    (∃ A : MulChar (Integer ⧸ C.val) ℂ, ∀ x, A (Ideal.Quotient.mk C.val x) = g x) →
    ∀ h, normalizedTransformValue K (fun x => f x * g x) h =
      (f (normalizedGenerator C) * g (normalizedGenerator B)) *
        (normalizedTransformValue B f h * normalizedTransformValue C g h)

def frequencyStatement : Prop :=
  ∀ (I : NonzeroIdeal) (f : Integer → ℂ), HasPrimitiveCharacter I.val f →
    ∀ h, normalizedTransformValue I f h = star (f h) * gaussValue I f

def normStatement : Prop :=
  ∀ (I : NonzeroIdeal) (f : Integer → ℂ), HasPrimitiveCharacter I.val f →
    ‖gaussValue I f‖ = 1

def unitStatement : Prop :=
  ∀ (I : NonzeroIdeal), I.val = ⊤ →
    ∀ h, normalizedTransformValue I (fun _ => 1) h = 1

def mixedStatement : Prop :=
  ∀ moduli S (d I : NonzeroIdeal), ValidExclusions moduli S →
    IsGood S d.val → SexticSieveDefs.Spec.sixthPowerFreeValue d →
    I.val = SexticSieveDefs.Spec.radicalValue d →
    ‖gaussValue I (sexticSymbol d)‖ = 1 ∧
      ∀ h, normalizedTransformValue I (sexticSymbol d) h =
        star (sexticSymbol d h) * gaussValue I (sexticSymbol d)

end

end OrdinaryV89.SexticMixedGauss.Spec
