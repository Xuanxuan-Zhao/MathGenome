import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Eis
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace LocalUniformity.Eisenstein.ResidueSpec

def primeResidueStatement : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime →
    P.val.IsMaximal ∧ Finite (Integer ⧸ P.val) ∧ IsCyclic (Integer ⧸ P.val)ˣ

def splitStatement : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 →
    ∃ a b : ZMod p, a ≠ b ∧ a ^ 2 + a + 1 = 0 ∧ b ^ 2 + b + 1 = 0 ∧
      (∀ c : ZMod p, c ^ 2 + c + 1 = 0 ↔ c = a ∨ c = b) ∧
      ∃ P Q : NonzeroIdeal, P ≠ Q ∧ P.val.IsMaximal ∧ Q.val.IsMaximal ∧
        principal (p : Integer) = P.val * Q.val ∧ idealNorm P = p ∧ idealNorm Q = p ∧
        (∀ R : Ideal Integer, R.IsPrime → (p : Integer) ∈ R → R = P.val ∨ R = Q.val) ∧
        ∃ (eP : (Integer ⧸ P.val) ≃+* ZMod p) (eQ : (Integer ⧸ Q.val) ≃+* ZMod p),
          eP (Ideal.Quotient.mk P.val integralOmega) = a ∧
          eQ (Ideal.Quotient.mk Q.val integralOmega) = b

def inertStatement : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 →
    (∀ a : ZMod p, a ^ 2 + a + 1 ≠ 0) ∧
      ∃ P : NonzeroIdeal, P.val = principal (p : Integer) ∧ P.val.IsMaximal ∧
        idealNorm P = p ^ 2 ∧
        (∀ R : Ideal Integer, R.IsPrime → (p : Integer) ∈ R → R = P.val) ∧
        ∃ e : (Integer ⧸ P.val) ≃+* QuadraticAlgebra (ZMod p) (-1) (-1),
          e (Ideal.Quotient.mk P.val integralOmega) = ⟨0, 1⟩

def cubeRootsStatement : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime → (3 : Integer) ∉ P.val →
    Set.BijOn (Ideal.Quotient.mk P.val)
      {z : Integer | z ^ 3 = 1} {z : Integer ⧸ P.val | z ^ 3 = 1}

def sixthRootsStatement : Prop :=
  ∀ P : NonzeroIdeal, P.val.IsPrime → (6 : Integer) ∉ P.val →
    Set.BijOn (Ideal.Quotient.mk P.val)
      {z : Integer | z ^ 6 = 1} {z : Integer ⧸ P.val | z ^ 6 = 1}

end LocalUniformity.Eisenstein.ResidueSpec
