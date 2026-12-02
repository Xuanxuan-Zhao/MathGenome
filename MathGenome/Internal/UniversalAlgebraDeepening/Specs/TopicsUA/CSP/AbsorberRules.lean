import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent specifications for CS09, elementary rules for absorption. -/

namespace TopicsUA.CSP.AbsorberRulesSpec

open UniversalAlgebra AbsorptionSpec

universe s u v w

variable {S : Signature.{s}} {A : Type u} {B : Type v} {I : Type w}
variable {M : Algebra S A} {N : Algebra S B} {U V : Set A} {W : Set B} {R : Set (A × B)}

def trans : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A}
    (hU : IsSubuniverse M U) {V : Set U},
      absorbs M U → absorbs hU.algebra V → absorbs M (Subtype.val '' V)

def restrict : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A}
    (hV : IsSubuniverse M V),
      absorbs M U → (Subtype.val ⁻¹' U : Set V).Nonempty →
        absorbs hV.algebra (Subtype.val ⁻¹' U)

def inter : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U V : Set A},
    absorbs M U → absorbs M V → (U ∩ V).Nonempty → absorbs M (U ∩ V)

def sInter : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A} {F : Set (Set A)},
    (∀ U ∈ F, absorbs M U) → (⋂₀ F).Nonempty → absorbs M (⋂₀ F)

def commonWitness : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} [Finite I] {C : I → Type u}
    {M : ∀ i, Algebra S (C i)} {U : ∀ i, Set (C i)},
      (∀ i, absorbs (M i) (U i)) →
        ∃ (n : Nat) (t : Term S (Fin n)), 0 < n ∧ ∀ i, absorbsWith (M i) (U i) t

def rightNeighborsSubalgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} {U : Set A},
      compatible M N R → IsSubuniverse M U → (rightNeighbors R U).Nonempty →
        IsSubuniverse N (rightNeighbors R U) ∧ (rightNeighbors R U).Nonempty

def leftNeighborsSubalgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} {W : Set B},
      compatible M N R → IsSubuniverse N W → (leftNeighbors R W).Nonempty →
        IsSubuniverse M (leftNeighbors R W) ∧ (leftNeighbors R W).Nonempty

def rightNeighborsAbsorbs : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} {U : Set A},
      compatible M N R → subdirect R → absorbs M U → absorbs N (rightNeighbors R U)

def leftNeighborsAbsorbs : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    {R : Set (A × B)} {W : Set B},
      compatible M N R → subdirect R → absorbs N W → absorbs M (leftNeighbors R W)

def productRestrict : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} [Finite I] {C : I → Type u}
    {M : ∀ i, Algebra S (C i)} {R : Set (∀ i, C i)} (hR : IsSubuniverse (Algebra.pi M) R)
    (J : Set I) (U : ∀ j : J, Set (C j)),
      (∀ j : J, absorbs (M j) (U j)) →
        {r : R | ∀ j : J, r.val j ∈ U j}.Nonempty →
          absorbs hR.algebra {r : R | ∀ j : J, r.val j ∈ U j}

def projectionAbsorbs : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} {C : I → Type u} {M : ∀ i, Algebra S (C i)}
    {R : Set (∀ i, C i)} (hR : IsSubuniverse (Algebra.pi M) R) {U : Set R},
      absorbs hR.algebra U → ∀ i : I,
        let f := (Hom.piProj M i).comp hR.inclusion
        absorbs f.rangeAlgebra (f.toRange '' U)

end TopicsUA.CSP.AbsorberRulesSpec
