import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticMixedGauss
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticBlockSizes

namespace OrdinaryV89.SexticSeparatePhases.Spec

open LocalUniformity.Eisenstein
open CoeffSpec (Coprime Squarefree Good)
open SexticSieveDefs.Spec
open SexticSieveSymbols.Spec (HasPrimitiveCharacter differenceExponent)
open SexticMixedGauss.Spec (gaussValue normalizedTransformValue)
open scoped BigOperators
open Classical

noncomputable section

abbrev gen := normalizedGenerator
abbrev res (x : NonzeroIdeal) := QuadraticSpec.residue 4 (gen x)

/-- A fixed conductor together with its character, retaining zero extension. -/
def phaseCharacter (f : Integer → ℂ) (x y : NonzeroIdeal) (a : Integer) : ℂ :=
  f a * sexticSymbol x a * star (sexticSymbol y a)

/-- The fixed part of the difference of the two columns uses the columns
with their exponent-one parts removed. -/
def fixedCharacterStatement : Prop :=
  ∀ moduli S (u v : NonzeroIdeal), Good moduli S u → Good moduli S v →
    sixthPowerFreeValue u → sixthPowerFreeValue v →
    ∃ d c₀ : NonzeroIdeal,
      c₀.val = conductorValue u v ∧
      (∀ P, idealValuation P d = differenceExponent P u v) ∧
      HasPrimitiveCharacter c₀.val (sexticSymbol d) ∧
      ∀ (x y b b' : NonzeroIdeal), Good moduli S x → Good moduli S y →
        Squarefree x → Squarefree y →
        Coprime x u → Coprime x v → Coprime y u → Coprime y v → Coprime x y →
        b.val = u.val * x.val → b'.val = v.val * y.val →
        Coprime c₀ x ∧ Coprime c₀ y ∧
        matchingRadicalValue b b' = matchingRadicalValue u v ∧
        conductorValue b b' = c₀.val * x.val * y.val ∧
        HasPrimitiveCharacter (conductorValue b b') (phaseCharacter (sexticSymbol d) x y) ∧
        ∀ a : Integer, sexticSymbol b a * star (sexticSymbol b' a) =
          (if IsUnit (Ideal.Quotient.mk (matchingRadicalValue u v) a) then (1 : ℂ) else 0) *
            phaseCharacter (sexticSymbol d) x y a

def gaussProductStatement : Prop :=
  ∀ (c₀ x y c : NonzeroIdeal) (f : Integer → ℂ),
    HasPrimitiveCharacter c₀.val f →
    HasPrimitiveCharacter x.val (sexticSymbol x) →
    HasPrimitiveCharacter y.val (sexticSymbol y) →
    Coprime c₀ x → Coprime c₀ y → Coprime x y → c.val = c₀.val * x.val * y.val →
    gaussValue c (phaseCharacter f x y) =
      gaussValue c₀ f * gaussValue x (sexticSymbol x) *
        gaussValue y (fun a => star (sexticSymbol y a)) *
        f (gen x * gen y) * sexticSymbol x (gen c₀ * gen y) *
        star (sexticSymbol y (gen c₀ * gen x))

/-- The common factor of the two coefficients on fixed residue classes. -/
def commonPhase (c₀ e : NonzeroIdeal) (f : Integer → ℂ) (h : Integer) : ℂ :=
  gaussValue c₀ f * f (gen e) * star (f h)

/-- The kernel can depend jointly on both column norms and on the dual row.
The complex coefficients are chosen before the row, and the same choices
work for every finite pair of column families and every kernel. -/
def separatedSumStatement : Prop :=
  ∀ moduli S (c₀ e : NonzeroIdeal) (f : Integer → ℂ),
    ValidExclusions moduli S → HasPrimitiveCharacter c₀.val f →
    ∀ r₁ r₂ : QuadraticSpec.Residues 4,
    ∀ (z₁ z₂ : NonzeroIdeal → ℂ),
    ∃ (s : ℂ) (a₁ a₂ : NonzeroIdeal → ℂ),
      ‖s‖ ≤ 1 ∧ (∀ x, ‖a₁ x‖ ≤ ‖z₁ x‖) ∧ (∀ y, ‖a₂ y‖ ≤ ‖z₂ y‖) ∧
      ∀ (L R : Finset NonzeroIdeal),
        (∀ x ∈ L, IsGood S x.val ∧ Squarefree x ∧ Coprime c₀ x ∧ res x = r₁) →
        (∀ y ∈ R, IsGood S y.val ∧ Squarefree y ∧ Coprime c₀ y ∧ res y = r₂) →
        ∀ (c : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal),
          (∀ x ∈ L, ∀ y ∈ R, (c x y).val = c₀.val * x.val * y.val) →
        ∀ (omitUnitPair : Bool) (h : Integer) (K : NonzeroIdeal → NonzeroIdeal → ℂ),
          (∑ x ∈ L, ∑ y ∈ R,
            if Coprime x y ∧ ¬ (omitUnitPair = true ∧ x.val = ⊤ ∧ y.val = ⊤) then
              K x y * z₁ x * star (z₂ y) * phaseCharacter f x y (gen e) *
                normalizedTransformValue (c x y) (phaseCharacter f x y) h
            else 0) =
          commonPhase c₀ e f h * s *
          (∑ x ∈ L, ∑ y ∈ R,
            if omitUnitPair = true ∧ x.val = ⊤ ∧ y.val = ⊤ then 0 else
              (∑ᶠ t : NonzeroIdeal,
                if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) else 0) *
              (K x y * (a₁ x * star (sexticSymbol x h)) * (a₂ y * sexticSymbol y h)))

/-- Reversed ideal inclusion expresses divisibility. -/
def mobiusCoprimalityStatement : Prop :=
  ∀ x y : NonzeroIdeal,
    (∑ᶠ t : NonzeroIdeal,
      if x.val ≤ t.val ∧ y.val ≤ t.val then (idealMobius t : ℂ) else 0) =
    if Coprime x y then 1 else 0

/-- The fixed common radical characterizes the surviving pairs in the
Cartesian product of the two separately restricted column families. -/
def commonRadicalStatement : Prop :=
  ∀ (u v x y b b' : NonzeroIdeal), Squarefree x → Squarefree y →
    Coprime x u → Coprime x v → Coprime y u → Coprime y v →
    b.val = u.val * x.val → b'.val = v.val * y.val →
    (commonRadicalValue b b' = commonRadicalValue u v ↔ Coprime x y) ∧
    (Coprime x y → (b = b' ↔ u = v ∧ x.val = ⊤ ∧ y.val = ⊤))

def commonPhaseBound : Prop :=
  ∀ (c₀ e : NonzeroIdeal) (f : Integer → ℂ), HasPrimitiveCharacter c₀.val f →
    ∀ h, ‖commonPhase c₀ e f h‖ ≤ 1

/-- Identification of the fixed and linear factors for an actual pair of columns. -/
def columnDataStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (b b' g d₁ d₂ y₁ y₂ x₁ x₂ : NonzeroIdeal),
    IsGood S b.val → IsGood S b'.val → sixthPowerFreeValue b → sixthPowerFreeValue b' →
    g.val = commonRadicalValue b b' →
    d₁.val = sharedPartValue b g.val → d₂.val = sharedPartValue b' g.val →
    y₁.val = higherPartValue b g.val → y₂.val = higherPartValue b' g.val →
    x₁.val = linearPartValue b g.val → x₂.val = linearPartValue b' g.val →
    ∀ (u v : NonzeroIdeal), u.val = d₁.val * y₁.val → v.val = d₂.val * y₂.val →
      b.val = u.val * x₁.val ∧ b'.val = v.val * x₂.val ∧
      IsGood S u.val ∧ IsGood S v.val ∧ sixthPowerFreeValue u ∧ sixthPowerFreeValue v ∧
      IsGood S x₁.val ∧ IsGood S x₂.val ∧ Squarefree x₁ ∧ Squarefree x₂ ∧
      Coprime y₁ y₂ ∧ Coprime x₁ y₂ ∧ Coprime x₂ y₁ ∧
      Coprime x₁ u ∧ Coprime x₁ v ∧ Coprime x₂ u ∧ Coprime x₂ v ∧ Coprime x₁ x₂ ∧
      (b = b' ↔ differingRadicalValue b b' = ⊤ ∧
        y₁.val = ⊤ ∧ y₂.val = ⊤ ∧ x₁.val = ⊤ ∧ x₂.val = ⊤)

end

end OrdinaryV89.SexticSeparatePhases.Spec
