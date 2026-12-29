import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.RingTheory.Coprime.Basic

noncomputable section
namespace JointExpansions.AN13
open Polynomial

variable {a b : ℝ}

/-- Equality on the entire closed interval with a nowhere singular quotient. -/
def RepresentsRatio (f : C(Set.Icc a b, ℝ)) (p q : ℝ[X]) : Prop :=
  ∀ x : Set.Icc a b, q.eval x.val ≠ 0 ∧ f x = p.eval x.val / q.eval x.val

def ReducedRatio (m n : ℕ) (f : C(Set.Icc a b, ℝ)) (p q : ℝ[X]) : Prop :=
  p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ RepresentsRatio f p q ∧
  IsCoprime p q ∧ (∀ x : Set.Icc a b, 0 < q.eval x.val) ∧ (p = 0 → q = 1)

def rationalClass (a b : ℝ) (m n : ℕ) : Set C(Set.Icc a b, ℝ) :=
  {f | ∃ p q, ReducedRatio m n f p q}

open scoped Classical in
def ratioDefect (m n : ℕ) (p q : ℝ[X]) : ℕ :=
  if p = 0 then n else min (m - p.natDegree) (n - q.natDegree)

/-- On the rational class the set of possible defects is a singleton. -/
def rationalDefect (m n : ℕ) (f : C(Set.Icc a b, ℝ)) : ℕ :=
  sInf {d | ∃ p q, ReducedRatio m n f p q ∧ ratioDefect m n p q = d}

namespace Expected
def rationalClassType := ∀ a b : ℝ, ℕ → ℕ → Set C(Set.Icc a b, ℝ)
def rationalDefectType := ∀ {a b : ℝ}, ℕ → ℕ → C(Set.Icc a b, ℝ) → ℕ

def ratioNormalization : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (m n : ℕ) (f : C(Set.Icc a b, ℝ)),
    f ∈ rationalClass a b m n ↔
    ∃ p q : ℝ[X], p.natDegree ≤ m ∧ q.natDegree ≤ n ∧ RepresentsRatio f p q

def ratioCross : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {f : C(Set.Icc a b, ℝ)} {p q r s : ℝ[X]},
    RepresentsRatio f p q → RepresentsRatio f r s → p * s = r * q

def ratioUniqueness : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {f : C(Set.Icc a b, ℝ)} {p q r s : ℝ[X]},
    RepresentsRatio f p q → RepresentsRatio f r s → IsCoprime p q → IsCoprime r s →
    q ∣ s ∧ s ∣ q ∧ (∃ c : ℝ, c ≠ 0 ∧ r = Polynomial.C c * p ∧ s = Polynomial.C c * q) ∧
    p.degree = r.degree ∧ q.degree = s.degree ∧
    ∀ m n, ratioDefect m n p q = ratioDefect m n r s

def rationalDefectEq : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} {f : C(Set.Icc a b, ℝ)} {p q : ℝ[X]},
    ReducedRatio m n f p q → rationalDefect m n f = ratioDefect m n p q

def zeroRatio : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ m n : ℕ,
    ReducedRatio m n (0 : C(Set.Icc a b, ℝ)) 0 1 ∧
    rationalDefect m n (0 : C(Set.Icc a b, ℝ)) = n

end Expected
end JointExpansions.AN13
