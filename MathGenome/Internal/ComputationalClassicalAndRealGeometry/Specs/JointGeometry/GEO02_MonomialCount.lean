import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic

namespace JointGeometry.MonomialCount

/-- The total degree of an exponent vector in (n) variables. -/
def exponentDegree {n : ℕ} (a : Fin n → ℕ) : ℕ :=
  ∑ i, a i

private def exponentEmbedding (n d : ℕ) : (Fin n → Fin (d + 1)) ↪ (Fin n → ℕ) where
  toFun a i := a i
  inj' := by
    intro a b h
    exact funext fun i => Fin.ext (congrFun h i)

/-- Enumerate exponents of degree at most (d) by filtering the coordinate box. -/
def exponentsUpTo (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ.map (exponentEmbedding n d)).filter (fun a => exponentDegree a ≤ d)

/-- Enumerate exponents of degree exactly (d). -/
def exponentsOfDegree (n d : ℕ) : Finset (Fin n → ℕ) :=
  (exponentsUpTo n d).filter (fun a => exponentDegree a = d)

namespace Specs

def memExponentsUpTo : Prop :=
  ∀ (n d : ℕ) (a : Fin n → ℕ), a ∈ exponentsUpTo n d ↔ exponentDegree a ≤ d

def memExponentsOfDegree : Prop :=
  ∀ (n d : ℕ) (a : Fin n → ℕ), a ∈ exponentsOfDegree n d ↔ exponentDegree a = d

def cardExponentsOfDegree : Prop :=
  ∀ (n d : ℕ), (exponentsOfDegree n d).card = Nat.choose (n + d - 1) d

def cardExponentsOfDegreeZeroZero : Prop :=
  (exponentsOfDegree 0 0).card = 1

def cardExponentsOfDegreeZeroPos : Prop :=
  ∀ d : ℕ, 0 < d → (exponentsOfDegree 0 d).card = 0

def cardExponentsUpTo : Prop :=
  ∀ (n d : ℕ), (exponentsUpTo n d).card = Nat.choose (n + d) n

end Specs
end JointGeometry.MonomialCount
