import Mathlib.SetTheory.ZFC.Ordinal
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms

universe s w u v x

namespace UniversalAlgebra

/-- A small type of elements of the given set, with the original elements recoverable. -/
abbrev SetElements (C : ZFSet.{w}) : Type w := Shrink.{w} ↥C

/-- A nonempty algebra with an actual set as carrier in the ZFC universe.
The carrier set is part of the model even when another model is isomorphic to it. -/
structure SetAlg (S : Signature.{s}) where
  carrierSet : ZFSet.{w}
  algebra : Algebra S (SetElements carrierSet)
  nonempty : Nonempty (SetElements carrierSet)

abbrev SetAlg.Carrier {S : Signature.{s}} (A : SetAlg.{s,w} S) : Type w :=
  SetElements A.carrierSet

abbrev SetAlgClass (S : Signature.{s}) := SetAlg.{s,w} S → Prop

namespace SetAlgebraSpec

noncomputable def elementsEquiv (C : ZFSet.{w}) : SetElements C ≃ ↥C :=
  (equivShrink ↥C).symm

noncomputable def ordinalLabel (A : Type u) [Small.{w} A] (a : A) : ZFSet.{w} :=
  (Ordinal.typein WellOrderingRel (equivShrink A a)).toZFSet

private theorem ordinalLabel_injective (A : Type u) [Small.{w} A] :
    Function.Injective (ordinalLabel.{w} A) :=
  Ordinal.toZFSet_injective.comp
    ((Ordinal.typein_injective WellOrderingRel).comp (equivShrink A).injective)

/-- A set representative for any type small in this ZFC universe. -/
noncomputable def setOfType (A : Type u) [Small.{w} A] : ZFSet.{w} :=
  ZFSet.range (ordinalLabel.{w} A)

noncomputable def equivElements (A : Type u) [Small.{w} A] :
    A ≃ SetElements (setOfType.{w} A) :=
  (Equiv.ofBijective
    (fun a : A => (⟨ordinalLabel.{w} A a, ZFSet.mem_range_self a⟩ :
      ↥(setOfType.{w} A)))
    ⟨fun _ _ h => ordinalLabel_injective A (congrArg Subtype.val h), fun b => by
      obtain ⟨a, ha⟩ := ZFSet.mem_range.mp b.property
      exact ⟨a, Subtype.ext ha⟩⟩).trans (equivShrink _)

/-- The graph of a set-indexed family of sets. The codomain can be a proper class. -/
noncomputable def setGraph (I : ZFSet.{w}) (f : SetElements I → ZFSet.{w}) : ZFSet.{w} :=
  ZFSet.range (fun i : SetElements I => ZFSet.pair ((elementsEquiv I i).val) (f i))

def SetGraphMem : Prop :=
  ∀ (I : ZFSet.{w}) (f : SetElements I → ZFSet.{w}) (a b : ZFSet.{w}),
    ZFSet.pair a b ∈ setGraph I f ↔
      ∃ i : SetElements I, (elementsEquiv I i).val = a ∧ f i = b

def DecodesSetFunction : Prop :=
  ∀ (I G : ZFSet.{w}),
    (∀ p ∈ G, ∃ a ∈ I, ∃ b : ZFSet.{w}, p = ZFSet.pair a b) →
    (∀ a ∈ I, ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ G) →
    ∃! f : SetElements I → ZFSet.{w}, setGraph I f = G

end SetAlgebraSpec

namespace SetAlg

open SetAlgebraSpec (setOfType equivElements)

noncomputable def ofAlgebra {S : Signature.{s}} {A : Type u} [Small.{w} A]
    (M : Algebra S A) (hA : Nonempty A) : SetAlg.{s,w} S where
  carrierSet := setOfType.{w} A
  algebra :=
    ⟨fun σ t => equivElements.{w} A (M.op σ (fun i => (equivElements.{w} A).symm (t i)))⟩
  nonempty := hA.map (equivElements.{w} A)

noncomputable def ofAlgebraIso {S : Signature.{s}} {A : Type u} [Small.{w} A]
    (M : Algebra S A) (hA : Nonempty A) : AlgIso M (ofAlgebra M hA : SetAlg.{s,w} S).algebra where
  toEquiv := equivElements.{w} A
  map_op' := fun σ t => by
    change equivElements.{w} A (M.op σ t) =
      equivElements.{w} A
        (M.op σ (fun i => (equivElements.{w} A).symm (equivElements.{w} A (t i))))
    simp

end SetAlg

namespace SetAlgClass

def freeOn {S : Signature.{s}} {X : Type x} {F : Type u}
    (K : SetAlgClass.{s,w} S) (M : Algebra S F) (ι : X → F) : Prop :=
  ∀ A : SetAlg.{s,w} S, K A → ∀ assignment : X → A.Carrier,
    ∃! h : Hom M A.algebra, ∀ a, h (ι a) = assignment a

end SetAlgClass

end UniversalAlgebra

namespace UniversalAlgebra.SetAlgebraSpec

/-- Tuples are graphs of functions on the finite set of argument places. -/
noncomputable def tupleCode {n : Nat} {C : ZFSet.{w}} (t : Fin n → SetElements C) :
    ZFSet.{w} :=
  ZFSet.range (fun i : Fin n => ZFSet.pair (ordinalLabel.{w} (Fin n) i)
    (elementsEquiv C (t i)).val)

/-- Each operation graph uses the tuples of its specified arity as input. -/
noncomputable def operationGraph {S : Signature.{s}} (A : SetAlg.{s,w} S)
    (σ : S.Symbol) : ZFSet.{w} :=
  ZFSet.range (fun t : Fin (S.arity σ) → A.Carrier =>
    ZFSet.pair (tupleCode t) (elementsEquiv A.carrierSet (A.algebra.op σ t)).val)

/-- Coding retains the exact carrier set and the full graph of every named operation. -/
noncomputable def modelCode {S : Signature.{s}} [Small.{w} S.Symbol] (A : SetAlg.{s,w} S) :
    ZFSet.{w} :=
  ZFSet.pair A.carrierSet
    (setGraph (setOfType.{w} S.Symbol)
      (fun i => operationGraph A ((equivElements.{w} S.Symbol).symm i)))

def ModelCodeInjective : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol],
    Function.Injective (modelCode (S := S) : SetAlg.{s,w} S → ZFSet.{w})

def ModelFamilyGraphType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (I G : ZFSet.{w}),
    (∀ p ∈ G, ∃ a ∈ I, ∃ B : SetAlg.{s,w} S, p = ZFSet.pair a (modelCode B)) →
    (∀ a ∈ I, ∃! b : ZFSet.{w}, ZFSet.pair a b ∈ G) →
    ∃! B : SetElements I → SetAlg.{s,w} S, setGraph I (fun i => modelCode (B i)) = G

end UniversalAlgebra.SetAlgebraSpec

namespace UniversalAlgebra.SetAlgebraSpec

def IsOperationGraph (C : ZFSet.{w}) (n : Nat) (G : ZFSet.{w}) : Prop :=
  (∀ p ∈ G, ∃ t : Fin n → SetElements C, ∃ b ∈ C, p = ZFSet.pair (tupleCode t) b) ∧
    (∀ t : Fin n → SetElements C, ∃! b, b ∈ C ∧ ZFSet.pair (tupleCode t) b ∈ G)

def ModelCodeComplete : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (C : ZFSet.{w}),
    Nonempty (SetElements C) → ∀ f : S.Symbol → ZFSet.{w},
    (∀ σ, IsOperationGraph C (S.arity σ) (f σ)) →
    ∃! A : SetAlg.{s,w} S, modelCode A = ZFSet.pair C
      (setGraph (setOfType.{w} S.Symbol)
        (fun i => f ((equivElements.{w} S.Symbol).symm i)))

end UniversalAlgebra.SetAlgebraSpec

namespace UniversalAlgebra.SetAlgebraSpec

def ClassCodeMembershipType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] (K : SetAlgClass.{s,w} S)
    (A : SetAlg.{s,w} S),
    modelCode A ∈ (Set.range (modelCode (S := S) ∘ Subtype.val : {B // K B} → ZFSet.{w})) ↔ K A

def ModelCodesProperType : Prop :=
  ∀ (S : Signature.{s}) [Small.{w} S.Symbol],
    ¬ ∃ C : ZFSet.{w}, ∀ z : ZFSet.{w}, z ∈ C ↔
      ∃ A : SetAlg.{s,w} S, modelCode A = z

end UniversalAlgebra.SetAlgebraSpec
