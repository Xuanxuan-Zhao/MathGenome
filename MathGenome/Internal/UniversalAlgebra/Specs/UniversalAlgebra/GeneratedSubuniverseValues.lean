import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subuniverses

universe s u x

namespace UniversalAlgebra.GeneratedSubuniverseSpec

open SubuniverseSpec TermSyntaxSpec

def GeneratedSubuniverseType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set A → Set A

/-- The intersection of all subuniverses that contain the generators. -/
def generatedSubuniverseValue : GeneratedSubuniverseType.{s, u} :=
  fun M U => ⋂₀ {V : Set _ | isSubuniverseValue M V ∧ U ⊆ V}

def IsSubuniverse : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (U : Set A),
    isSubuniverseValue M (generatedSubuniverseValue M U)

def Subset : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (U : Set A),
    U ⊆ generatedSubuniverseValue M U

def Least : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A},
    isSubuniverseValue M V → U ⊆ V → generatedSubuniverseValue M U ⊆ V

def MemIffFiniteTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A} {a : A},
    a ∈ generatedSubuniverseValue M U ↔
      ∃ (n : ℕ) (t : Term S (Fin n)) (v : Fin n → A),
        (∀ i, v i ∈ U) ∧ evalValue M v t = a

def MemIffTermOfSupport : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A} {a : A},
    a ∈ generatedSubuniverseValue M U ↔
      ∃ (X : Type x) (t : Term S X) (v : X → A),
        (∀ i ∈ supportValue t, v i ∈ U) ∧ evalValue M v t = a

def MemEmptyIffClosedTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {a : A},
    a ∈ generatedSubuniverseValue M ∅ ↔
      ∃ t : Term S (Fin 0), evalValue M Fin.elim0 t = a

end UniversalAlgebra.GeneratedSubuniverseSpec
