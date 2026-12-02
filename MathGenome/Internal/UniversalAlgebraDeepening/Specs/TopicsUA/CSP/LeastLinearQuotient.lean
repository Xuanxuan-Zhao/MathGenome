import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The linear part of ZF01 for a finite nonempty special WNU domain. -/

namespace TopicsUA.CSP.LeastLinearQuotientSpec

open UniversalAlgebra

universe u

/-- The intersection of the full-cover linear congruences. The empty
intersection is the total congruence. -/
def leastLinearCongruence {m : ℕ} {A : Type u} (w : (Fin m → A) → A) :
    Congruence (OperationIdentitiesSpec.algebra w) :=
  sInf {θ | Strong.StepsSpec.linear θ ∧ Strong.StepsSpec.leastExtension θ = Set.univ}

def leastLinearCongruenceType := type_of% (@leastLinearCongruence)

/-- A product of prime fields with coordinatewise summation, with the
empty product permitted at every arity. -/
def primeProductSum {m : ℕ} {A : Type u}
    (M : Algebra (OperationIdentitiesSpec.signature m) A) : Prop :=
  ∃ P : Affine.PrimeSpace, Nonempty (AlgIso M
    (OperationIdentitiesSpec.algebra (Affine.BasicSpec.sumInputs P)))

def primeProductSumType := type_of% (@primeProductSum)

/-- In the arity range of the shared affine presentation, idempotence
forces each nonempty prime block to satisfy the characteristic condition. -/
def primeProductSumIffIsPrimeLinear : Prop :=
  ∀ {m : ℕ} {A : Type u} (M : Algebra (OperationIdentitiesSpec.signature m) A),
    3 ≤ m → (∀ x : A, M.op () (fun _ => x) = x) →
    (primeProductSum M ↔ Affine.BasicSpec.isPrimeLinear M)

/-- Least among all congruences whose quotient has a finite prime-field
product presentation, including the one-element product. -/
def isLeastPrimeLinearQuotient : Prop :=
  ∀ {m : ℕ} {A : Type u} [Finite A] [Nonempty A] (w : (Fin m → A) → A),
    OperationIdentitiesSpec.specialWNU w →
    IsLeast {θ : Congruence (OperationIdentitiesSpec.algebra w) |
      primeProductSum θ.quotientAlgebra} (leastLinearCongruence w)

/-- The full-cover linear congruences are exactly those giving a strong
linear step on the whole domain by selecting a class. -/
def fullCoverLinearClass : Prop :=
  ∀ {m : ℕ} {A : Type u} [Finite A] {w : (Fin m → A) → A}
    (θ : Congruence (OperationIdentitiesSpec.algebra w)) (a : A),
    OperationIdentitiesSpec.specialWNU w →
    (Strong.StepsSpec.dividingStep () .L θ {b | θ a b} Set.univ ↔
      Strong.StepsSpec.linear θ ∧ Strong.StepsSpec.leastExtension θ = Set.univ)

/-- Each class is inclusion-minimal among the nonempty multiple linear
restrictions of the whole domain. The weak step allows the empty
intersection (the whole domain). -/
def minimalMLClass : Prop :=
  ∀ {m : ℕ} {A : Type u} [Finite A] {w : (Fin m → A) → A} (a : A),
    OperationIdentitiesSpec.specialWNU w →
    let C : Set A := {b | leastLinearCongruence w a b}
    Strong.StepsSpec.isWeakStep (M := OperationIdentitiesSpec.algebra w) () (.multiple .L) C Set.univ ∧
      ∀ D : Set A, Strong.StepsSpec.isWeakStep (M := OperationIdentitiesSpec.algebra w) () (.multiple .L) D Set.univ →
        D ⊆ C → D = C

end TopicsUA.CSP.LeastLinearQuotientSpec
