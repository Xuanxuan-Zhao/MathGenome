import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedCongruences
import Mathlib.Order.CompleteSublattice

universe s u i

namespace UniversalAlgebra.CongruenceLatticeSpec

variable {S : Signature.{s}} {A : Type u}

def CompleteLatticeType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, CompleteLattice (Congruence M)

/-- The complete lattice determined by the inherited inclusion order and intersections. -/
@[instance_reducible] def latticeValue {M : Algebra S A} : CompleteLattice (Congruence M) :=
  @completeLatticeOfInf (Congruence M) inferInstance
    ⟨GeneratedCongruencesSpec.intersectionValue⟩
    (fun _ => ⟨fun θ hθ _ _ hab => hab θ hθ, fun _ h _ _ hab _ hθ => h hθ hab⟩)

attribute [local instance] latticeValue

def ExistsCompleteSublatticeType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    ∃ L : CompleteSublattice (Setoid A),
      (L : Set (Setoid A)) = Set.range (Congruence.toSetoid (M := M))

def ToSetoidSInfType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M)),
    (sInf C).toSetoid = sInf (Congruence.toSetoid '' C)

def ToSetoidSSupType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M)),
    (sSup C).toSetoid = sSup (Congruence.toSetoid '' C)

def SInfRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M))
    (a b : A), sInf C a b ↔ ∀ θ ∈ C, θ a b

def SSupRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M))
    (a b : A), sSup C a b ↔
      Relation.ReflTransGen (fun x y => ∃ θ ∈ C, θ x y) a b

def IInfRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {I : Sort i}
    (C : I → Congruence M) (a b : A), (⨅ j, C j) a b ↔ ∀ j, C j a b

def ISupRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {I : Sort i}
    (C : I → Congruence M) (a b : A), (⨆ j, C j) a b ↔
      Relation.ReflTransGen (fun x y => ∃ j, C j x y) a b

def InfRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ φ : Congruence M)
    (a b : A), (θ ⊓ φ) a b ↔ θ a b ∧ φ a b

def SupRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ φ : Congruence M)
    (a b : A), (θ ⊔ φ) a b ↔ Relation.ReflTransGen (fun x y => θ x y ∨ φ x y) a b

def TopEqTotalType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    (⊤ : Congruence M) = GeneratedCongruencesSpec.totalValue M

def BotEqDiagonalType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    (⊥ : Congruence M) = GeneratedCongruencesSpec.diagonalValue M

end UniversalAlgebra.CongruenceLatticeSpec
