import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

namespace LocalUniformity.Eisenstein

noncomputable section
open Classical

open scoped BigOperators

def integralOmega : Integer := ⟨0, 1⟩

def ramifiedInteger : Integer := 1 + 2 * integralOmega

def principal (x : Integer) : Ideal Integer := Ideal.span {x}

def idealNorm (I : NonzeroIdeal) : ℕ := Nat.card (Integer ⧸ I.val)

def idealValuation (P : Ideal Integer) (I : NonzeroIdeal) : ℕ :=
  if P.IsPrime ∧ P ≠ ⊥ then sSup {k : ℕ | I.val ≤ P ^ k} else 0

def idealMobius (I : NonzeroIdeal) : ℤ :=
  if ∀ P, idealValuation P I ≤ 1 then
    (-1) ^ (∑ᶠ P : Ideal Integer, idealValuation P I)
  else 0

def idealDivisorCount (I : NonzeroIdeal) : ℕ :=
  ∏ᶠ P : Ideal Integer, (idealValuation P I + 1)

def idealRadical (I : NonzeroIdeal) : Ideal Integer :=
  ∏ᶠ P : Ideal Integer, P ^ (min 1 (idealValuation P I))

def idealSquarefreePart (I : NonzeroIdeal) : Ideal Integer :=
  ∏ᶠ P : Ideal Integer, P ^ (idealValuation P I % 2)

def IsNormalizedGenerator (I : NonzeroIdeal) (x : Integer) : Prop :=
  principal x = I.val ∧
    ∃ k : ℕ, ∃ y : Integer, IsPrimary y ∧ x = ramifiedInteger ^ k * y

def normalizedGenerator (I : NonzeroIdeal) : Integer :=
  Classical.epsilon (IsNormalizedGenerator I)

namespace EisSpec

def coveringStatement : Prop :=
  (∀ z : ℂ, ∃ w ∈ lattice, ‖z - w‖ ≤ 1 / Real.sqrt 3) ∧
    ∃ z : ℂ, ∀ w ∈ lattice, 1 / Real.sqrt 3 ≤ ‖z - w‖

def divisionStatement : Prop :=
  ∀ a b : Integer, b ≠ 0 → ∃ q r : Integer,
    a = b * q + r ∧ normSquared (embedding r) ≤ normSquared (embedding b) / 3

def euclideanStatement : Prop := Nonempty (EuclideanDomain Integer)
def principalType := IsPrincipalIdealRing Integer
def factorizationType := UniqueFactorizationMonoid Integer

def normIndexStatement : Prop :=
  ∀ x : Integer, x ≠ 0 →
    (Nat.card (Integer ⧸ principal x) : ℝ) = normSquared (embedding x)

def unitsStatement : Prop :=
  ∀ u : Integer, IsUnit u ↔
    u ∈ ({1, -1, integralOmega, -integralOmega, integralOmega ^ 2,
      -(integralOmega ^ 2)} : Set Integer)

def unitsModuloThreeStatement : Prop :=
  ∀ v : Integer ⧸ principal 3, IsUnit v →
    ∃! u : Integer, IsUnit u ∧ Ideal.Quotient.mk (principal 3) u = v

def ramifiedStatement : Prop :=
  embedding integralOmega = omega ∧ embedding ramifiedInteger = lambda ∧
  ramifiedInteger ^ 2 = -3 ∧ normSquared (embedding ramifiedInteger) = 3 ∧
  (principal ramifiedInteger).IsPrime ∧
  ∀ P : Ideal Integer, P.IsPrime → 3 ∈ P → P = principal ramifiedInteger

def primaryGeneratorStatement : Prop :=
  ∀ I : NonzeroIdeal, I.val ⊔ principal 3 = ⊤ →
    ∃! x : Integer, principal x = I.val ∧ IsPrimary x

def normalizedGeneratorStatement : Prop :=
  ∀ I : NonzeroIdeal, IsNormalizedGenerator I (normalizedGenerator I) ∧
    ∀ x, IsNormalizedGenerator I x → x = normalizedGenerator I

def normalizedGeneratorPrimaryStatement : Prop :=
  ∀ I : NonzeroIdeal, I.val ⊔ principal 3 = ⊤ → IsPrimary (normalizedGenerator I)

def normalizedGeneratorMultiplicativeStatement : Prop :=
  ∀ I J K : NonzeroIdeal, K.val = I.val * J.val →
    normalizedGenerator K = normalizedGenerator I * normalizedGenerator J

def normalizedGeneratorRamifiedStatement : Prop :=
  ∀ I : NonzeroIdeal, I.val = principal ramifiedInteger →
    normalizedGenerator I = ramifiedInteger

def valuationStatement : Prop :=
  ∀ (P : Ideal Integer) (I : NonzeroIdeal), P.IsPrime → P ≠ ⊥ →
    ∀ k : ℕ, k ≤ idealValuation P I ↔ I.val ≤ P ^ k

def primeFactorizationStatement : Prop :=
  ∀ I : NonzeroIdeal,
    (Function.support fun P : Ideal Integer => idealValuation P I).Finite ∧
    (∏ᶠ P : Ideal Integer, P ^ idealValuation P I) = I.val

def mobiusSumStatement : Prop :=
  ∀ I : NonzeroIdeal,
    (∑ᶠ J : NonzeroIdeal, if I.val ≤ J.val then idealMobius J else 0) =
      if I.val = ⊤ then 1 else 0

def idealNormType := NonzeroIdeal → ℕ
def idealValuationType := Ideal Integer → NonzeroIdeal → ℕ
def idealMobiusType := NonzeroIdeal → ℤ
def idealDivisorCountType := NonzeroIdeal → ℕ
def idealRadicalType := NonzeroIdeal → Ideal Integer
def idealSquarefreePartType := NonzeroIdeal → Ideal Integer
def normalizedGeneratorType := NonzeroIdeal → Integer

end EisSpec
end
end LocalUniformity.Eisenstein
