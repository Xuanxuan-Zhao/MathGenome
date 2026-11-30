import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Directed
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedSubuniverseValues

universe s u v

namespace UniversalAlgebra.GeneratedSubuniverseClosureSpec

open GeneratedSubuniverseSpec

def MonotoneType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    Monotone (generatedSubuniverseValue M)

def IdempotentType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (U : Set A),
    generatedSubuniverseValue M (generatedSubuniverseValue M U) =
      generatedSubuniverseValue M U

def UnionFiniteType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (U : Set A),
    generatedSubuniverseValue M U =
      ⋃ (V : Set A) (_ : V ⊆ U ∧ V.Finite), generatedSubuniverseValue M V

def DirectedUnionType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (F : Set (Set A)),
    F.Nonempty → DirectedOn (· ⊆ ·) F →
      generatedSubuniverseValue M (⋃₀ F) =
        ⋃ (U : Set A) (_ : U ∈ F), generatedSubuniverseValue M U

def HomEqOnType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {f g : Hom M N} {U : Set A},
    Set.EqOn f g U → Set.EqOn f g (generatedSubuniverseValue M U)

end UniversalAlgebra.GeneratedSubuniverseClosureSpec
