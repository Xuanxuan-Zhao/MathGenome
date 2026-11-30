import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.CompactlyGenerated.Basic

universe s u

namespace UniversalAlgebra.CongruenceCompactnessSpec

open GeneratedCongruencesSpec (generatedValue)

attribute [local instance] CongruenceLatticeSpec.latticeValue

/-- Finite subsets give a nonempty directed family whose join is the generated
congruence. For this family the join is the union of its underlying relations. -/
def GeneratedEqDirectedSSupFiniteSubsetsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (R : Set (A × A)),
    let C : Set (Congruence M) :=
      {φ | ∃ P : Set (A × A), P.Finite ∧ P ⊆ R ∧
        generatedValue M (fun x y => (x, y) ∈ P) = φ}
    C.Nonempty ∧ DirectedOn (· ≤ ·) C ∧
      generatedValue M (fun x y => (x, y) ∈ R) = sSup C

def IsCompactElementIffFinitelyGeneratedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    IsCompactElement θ ↔
      ∃ R : Set (A × A), R.Finite ∧ generatedValue M (fun x y => (x, y) ∈ R) = θ

def GeneratedEmptyEqBotType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    generatedValue M (fun _ _ => False) = ⊥

def SSupPrincipalLeEqType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    sSup {φ : Congruence M | φ ≤ θ ∧
      ∃ p : A × A, generatedValue M (fun x y => (x, y) ∈ ({p} : Set (A × A))) = φ} = θ

def IsCompactlyGeneratedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    IsCompactlyGenerated (Congruence M)

end UniversalAlgebra.CongruenceCompactnessSpec
