import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace Specs.KTheoryFoundations.DualNumbers

open Polynomial

universe u

def ringType := Type u → Type u

abbrev ringValue (k : Type u) : Type u := TrivSqZeroExt k k

def epsType := (k : Type u) → [Field k] → ringValue k

def epsValue (k : Type u) [Field k] : ringValue k := TrivSqZeroExt.inr 1

def constantTermType := (k : Type u) → [Field k] → ringValue k →ₐ[k] k

def constantTermValue (k : Type u) [Field k] : ringValue k →ₐ[k] k :=
  TrivSqZeroExt.fstHom k k k

def epsSq : Prop :=
  ∀ (k : Type u) [Field k], (epsValue k) ^ 2 = 0

def localRing : Prop :=
  ∀ (k : Type u) [Field k], IsLocalRing (ringValue k)

def maximalIdeal : Prop :=
  ∀ (k : Type u) [Field k], IsLocalRing.maximalIdeal (ringValue k) = Ideal.span {epsValue k}

/-- The quotient by `(X²)`, with the stated images of the variable and coefficients
and with reduction given by the constant coefficient of each polynomial. -/
def polynomialPresentation : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : AdjoinRoot ((X : k[X]) ^ 2) ≃ₐ[k] ringValue k,
      e (AdjoinRoot.root _) = epsValue k ∧
      (∀ a : k, e (AdjoinRoot.mk _ (C a)) = TrivSqZeroExt.inl a) ∧
      ∀ p : k[X], constantTermValue k (e (AdjoinRoot.mk _ p)) = p.coeff 0

/-- The projection of the square-zero extension induces the residue-field identification. -/
def residuePresentation : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : IsLocalRing.ResidueField (ringValue k) ≃ₐ[k] k,
      ∀ x : ringValue k, e (IsLocalRing.residue (ringValue k) x) = constantTermValue k x

end Specs.KTheoryFoundations.DualNumbers
