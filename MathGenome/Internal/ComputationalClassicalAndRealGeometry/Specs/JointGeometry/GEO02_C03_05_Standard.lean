import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-! # Standard monomials and finite polynomial quotients -/

universe u v

set_option linter.checkUnivs false

namespace Specs.JointGeometry.Groebner

open MvPolynomial

variable {n : ℕ} {K : Type u} [Field K]

local notation "P[" n "," K "]" => MvPolynomial (Fin n) K
local notation "E[" n "]" => Fin n →₀ ℕ

def standardExponentsType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) → Ideal P[n,K] → Set E[n]

def standardExponentsValue (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal P[n,K]) : Set E[n] :=
  {a | monomial a (1 : K) ∉ initialIdealValue m I}

def existsStandardMonomialBasisType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    ∃ b : Module.Basis (standardExponentsValue m I) K (P[n,K] ⧸ I),
      ∀ a, b a = Ideal.Quotient.mk I (monomial a.1 (1 : K))

def finiteDimensionalIffPurePowersType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    (FiniteDimensional K (P[n,K] ⧸ I) ↔
      ∀ i : Fin n, ∃ e : ℕ, 0 < e ∧ (X i : P[n,K]) ^ e ∈ initialIdealValue m I)

def unitIdealStandardMonomialsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    (I = ⊤ ↔ ∃ g ∈ G, m.degree g = 0) ∧
    (I = ⊤ → IsEmpty (standardExponentsValue m I) ∧ Subsingleton (P[n,K] ⧸ I))

def leaderBoxBoundType := ∀ {n : ℕ}, List (Fin n → ℕ) → ℕ

/-- A uniform positive exponent greater than every coordinate of every leader. -/
def leaderBoxBoundValue {n : ℕ} (leaders : List (Fin n → ℕ)) : ℕ :=
  (leaders.toFinset.sup fun a => Finset.univ.sup a) + 1

/-- Divisibility by at least one leader, using only comparisons on naturals. -/
def leaderDividesValue {n : ℕ} (leaders : List (Fin n → ℕ)) (a : Fin n → ℕ) : Bool :=
  leaders.any fun d => decide (∀ i, d i ≤ a i)

def enumerateStandardExponentsType :=
  ∀ {n : ℕ}, List (Fin n → ℕ) → Option (Finset (Fin n → ℕ))

/-- Test the unit leader, then the pure powers, then filter the finite exponent box. -/
def enumerateStandardExponentsValue {n : ℕ} (leaders : List (Fin n → ℕ)) :
    Option (Finset (Fin n → ℕ)) :=
  if leaderDividesValue leaders 0 then some ∅
  else
    let B := leaderBoxBoundValue leaders
    if ∀ i : Fin n, leaderDividesValue leaders (fun j => if j = i then B else 0) = true then
      some (((Finset.univ : Finset (Fin n → Fin B)).image fun a i => (a i).val).filter
        fun a => leaderDividesValue leaders a = false)
    else none

def enumerateStandardExponentsNoneIffType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    (enumerateStandardExponentsValue (G.map fun g i => m.degree g i) = none ↔
      ¬ FiniteDimensional K (P[n,K] ⧸ I))

def enumerateStandardExponentsSomeType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    ∀ s, enumerateStandardExponentsValue (G.map fun g i => m.degree g i) = some s →
      (∀ a : E[n], (fun i => a i) ∈ s ↔ a ∈ standardExponentsValue m I) ∧
      ∀ i : Fin n, (X i : P[n,K]) ^ leaderBoxBoundValue (G.map fun g j => m.degree g j) ∈
        initialIdealValue m I

end Specs.JointGeometry.Groebner
