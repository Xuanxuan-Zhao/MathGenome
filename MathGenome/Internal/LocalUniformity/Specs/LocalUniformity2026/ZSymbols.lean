import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZResidue
import Mathlib.NumberTheory.JacobiSum.Basic

namespace LocalUniformity.Eisenstein

open Classical
open scoped BigOperators

noncomputable section

/-- Lift the Euler power in the residue field to an integral root of unity.
The two cases are separated so zero remains zero at every exponent. -/
def residueRoot (d : ℕ) (P : NonzeroIdeal) (a : Integer ⧸ P.val) : Integer :=
  if a = 0 then 0 else
    Classical.epsilon fun u : Integer =>
      u ^ d = 1 ∧ Ideal.Quotient.mk P.val u = a ^ ((idealNorm P - 1) / d)

def residueSymbol (d : ℕ) (P : NonzeroIdeal) (a : Integer ⧸ P.val) : ℂ :=
  embedding (residueRoot d P a)

/-- The integer exponent acts only on the nonzero local character values. -/
def localSymbolPower (d : ℕ) (P : NonzeroIdeal) (j : ℤ) (a : Integer) : ℂ :=
  if a ∈ P.val then 0 else residueSymbol d P (Ideal.Quotient.mk P.val a) ^ j

/-- Product over prime ideals with multiplicity. The unit ideal has empty product. -/
def residueSymbolPower (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a : Integer) : ℂ :=
  ∏ᶠ P : NonzeroIdeal, localSymbolPower d P j a ^ idealValuation P.val I

def cubicSymbol (I : NonzeroIdeal) (a : Integer) : ℂ := residueSymbolPower 3 I 1 a
def sexticSymbol (I : NonzeroIdeal) (a : Integer) : ℂ := residueSymbolPower 6 I 1 a
def quadraticSymbol (I : NonzeroIdeal) (a : Integer) : ℂ := residueSymbolPower 2 I 1 a

/-- The paper's phase using the chosen generator of the ideal. -/
def residuePhase (I : NonzeroIdeal) (a : Integer ⧸ I.val) : ℂ :=
  phase (embedding (Quotient.out a) / embedding (normalizedGenerator I))

def normalizedGaussSum (I : NonzeroIdeal) (j : ℤ) : ℂ :=
  (Real.sqrt (idealNorm I : ℝ) : ℂ)⁻¹ *
    ∑ᶠ a : Integer ⧸ I.val, residueSymbolPower 6 I j (Quotient.out a) * residuePhase I a

def primeGaussSum (P : NonzeroIdeal) (A : MulChar (Integer ⧸ P.val) ℂ) : ℂ :=
  ∑ᶠ a : Integer ⧸ P.val, A a * residuePhase P a

def primeJacobiSum (P : NonzeroIdeal)
    (A B : MulChar (Integer ⧸ P.val) ℂ) : ℂ :=
  ∑ᶠ a : Integer ⧸ P.val, A a * B (1 - a)

namespace SymbolsSpec

def residueRootType := (d : ℕ) → (P : NonzeroIdeal) → (Integer ⧸ P.val) → Integer
def residueSymbolType := (d : ℕ) → (P : NonzeroIdeal) → (Integer ⧸ P.val) → ℂ
def localSymbolPowerType := ℕ → NonzeroIdeal → ℤ → Integer → ℂ
def residueSymbolPowerType := ℕ → NonzeroIdeal → ℤ → Integer → ℂ
def symbolType := NonzeroIdeal → Integer → ℂ
def residuePhaseType := (I : NonzeroIdeal) → (Integer ⧸ I.val) → ℂ
def normalizedGaussSumType := NonzeroIdeal → ℤ → ℂ
def primeGaussSumType := (P : NonzeroIdeal) → MulChar (Integer ⧸ P.val) ℂ → ℂ
def primeJacobiSumType := (P : NonzeroIdeal) → MulChar (Integer ⧸ P.val) ℂ →
  MulChar (Integer ⧸ P.val) ℂ → ℂ

def SupportedDegree (d : ℕ) : Prop := d = 2 ∨ d = 3 ∨ d = 6

def rootStatement : Prop :=
  ∀ (d : ℕ) (P : NonzeroIdeal), SupportedDegree d → P.val.IsPrime → (d : Integer) ∉ P.val →
    residueRoot d P 0 = 0 ∧
    ∀ (a : Integer ⧸ P.val), a ≠ 0 → ∀ u : Integer,
      (u ^ d = 1 ∧ Ideal.Quotient.mk P.val u = a ^ ((idealNorm P - 1) / d)) ↔
        u = residueRoot d P a

def orderStatement : Prop :=
  ∀ (d : ℕ) (P : NonzeroIdeal), SupportedDegree d → P.val.IsPrime → (d : Integer) ∉ P.val →
    ∃ A : MulChar (Integer ⧸ P.val) ℂ, (∀ a, A a = residueSymbol d P a) ∧ orderOf A = d

def multipDenominatorStatement : Prop :=
  ∀ (d : ℕ) (j : ℤ) (I J K : NonzeroIdeal) (a : Integer), K.val = I.val * J.val →
    residueSymbolPower d K j a = residueSymbolPower d I j a * residueSymbolPower d J j a

def primePowerStatement : Prop :=
  ∀ (d : ℕ) (j : ℤ) (P I : NonzeroIdeal) (k : ℕ) (a : Integer),
    P.val.IsPrime → I.val = P.val ^ k →
    residueSymbolPower d I j a = localSymbolPower d P j a ^ k

def unitDenominatorStatement : Prop :=
  ∀ (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a : Integer), I.val = ⊤ →
    residueSymbolPower d I j a = 1

def nonunitStatement : Prop :=
  ∀ (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a : Integer), SupportedDegree d →
    (∀ P : NonzeroIdeal, P.val.IsPrime → I.val ≤ P.val → (d : Integer) ∉ P.val) →
    (residueSymbolPower d I j a = 0 ↔ ¬ IsUnit (Ideal.Quotient.mk I.val a))

def goodPowersStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (I : NonzeroIdeal),
    ValidExclusions moduli S → IsGood S I.val → ∀ a : Integer,
      residueSymbolPower 6 I 2 a = cubicSymbol I a ∧
      residueSymbolPower 6 I 3 a = quadraticSymbol I a

def phaseOnRepresentativesStatement : Prop :=
  ∀ (I : NonzeroIdeal) (a : Integer),
    residuePhase I (Ideal.Quotient.mk I.val a) =
      phase (embedding a / embedding (normalizedGenerator I))

def symbolOnRepresentativesStatement : Prop :=
  ∀ (d : ℕ) (I : NonzeroIdeal) (j : ℤ) (a b : Integer),
    Ideal.Quotient.mk I.val a = Ideal.Quotient.mk I.val b →
    residueSymbolPower d I j a = residueSymbolPower d I j b

def primitiveStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime →
    ∃ ψ : AddChar (Integer ⧸ P.val) ℂ, (∀ a, ψ a = residuePhase P a) ∧ ψ.IsPrimitive

def gaussNormStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → ∀ A : MulChar (Integer ⧸ P.val) ℂ,
    A ≠ 1 → ‖primeGaussSum P A‖ ^ 2 = (idealNorm P : ℝ)

def gaussConjStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → ∀ A : MulChar (Integer ⧸ P.val) ℂ,
    A ≠ 1 → primeGaussSum P A * primeGaussSum P A⁻¹ = A (-1) * (idealNorm P : ℂ)

def gaussJacobiStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → ∀ A B : MulChar (Integer ⧸ P.val) ℂ,
    A * B ≠ 1 → primeGaussSum P A * primeGaussSum P B =
      primeJacobiSum P A B * primeGaussSum P (A * B)

end SymbolsSpec

end

end LocalUniformity.Eisenstein
