import Mathlib.SetTheory.Cardinal.NatCard
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials

/-! Independent specifications for TC07. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.CloneSectionsSpec

variable {X : Type u}

def IsCloneWithConstantsType :=
  ∀ {X : Type u}, ((n : Nat) → ((Fin n → X) → X) → Prop) → Prop

/-- Membership is indexed by arity. Projections, constants and superpositions are members. -/
def isCloneWithConstantsValue (C : (n : Nat) → ((Fin n → X) → X) → Prop) : Prop :=
  (∀ {n : Nat} (i : Fin n), C n (fun x => x i)) ∧
  (∀ (n : Nat) (a : X), C n (fun _ => a)) ∧
  (∀ {k n : Nat} {f : (Fin k → X) → X} {g : Fin k → (Fin n → X) → X},
    C k f → (∀ i, C n (g i)) → C n (fun x => f (fun i => g i x)))

def EssentialCoordinateType :=
  ∀ {X : Type u} {n : Nat}, ((Fin n → X) → X) → Fin n → Prop

/-- The coordinate is essential when changing it alone can change the output. -/
def essentialCoordinateValue {n : Nat} (f : (Fin n → X) → X) (i : Fin n) : Prop :=
  ∃ (a : Fin n → X) (c d : X), f (Function.update a i c) ≠ f (Function.update a i d)

def ConstantSectionType :=
  ∀ {X : Type u} {n k : Nat}, ((Fin n → X) → X) →
    (Fin k ↪ Fin n) → (Fin n → X) → (Fin k → X) → X

/-- The embedding selects and orders the free coordinates. All others use the fixed tuple. -/
noncomputable def constantSectionValue {n k : Nat} (f : (Fin n → X) → X)
    (slots : Fin k ↪ Fin n) (a : Fin n → X) (x : Fin k → X) : X := by
  classical
  exact f (fun i => if h : ∃ j, slots j = i then x (Classical.choose h) else a i)

def IsPolynomialCloneWithConstantsType : Prop :=
  ∀ {S : UniversalAlgebra.Signature.{s}} {X : Type u} (M : UniversalAlgebra.Algebra S X),
    isCloneWithConstantsValue (fun _ f => LocalPolynomialsSpec.isPolynomialValue M f)

def ExistsEssentiallyBinarySectionType : Prop :=
  ∀ {X : Type u} {C : (n : Nat) → ((Fin n → X) → X) → Prop},
    isCloneWithConstantsValue C →
    ∀ {n : Nat} {f : (Fin n → X) → X}, C n f →
      (∃ i j : Fin n, i ≠ j ∧ essentialCoordinateValue f i ∧ essentialCoordinateValue f j) →
      ∃ (slots : Fin 2 ↪ Fin n) (a : Fin n → X),
        C 2 (constantSectionValue f slots a) ∧
          essentialCoordinateValue (constantSectionValue f slots a) 0 ∧
          essentialCoordinateValue (constantSectionValue f slots a) 1

def SectionEqIffType : Prop :=
  ∀ {X : Type u} [Finite X] {C : (n : Nat) → ((Fin n → X) → X) → Prop},
    isCloneWithConstantsValue C → 3 ≤ Nat.card X →
    (∀ g : X → X, C 1 (fun x => g (x 0)) →
      (∀ c d, g c = g d) ∨ Function.Bijective g) →
    ∀ {n : Nat} {f : (Fin n → X) → X}, C n f →
      ∀ (i : Fin n) (c d : X) (a b : Fin n → X),
        f (Function.update a i c) = f (Function.update a i d) ↔
          f (Function.update b i c) = f (Function.update b i d)

end TopicsUA.Tame.CloneSectionsSpec
