import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs

universe w
namespace JointFoundations.FND02.Core

/- V is the carrier of the ambient membership interpretation. The ZFC
hypothesis belongs to the applications. M and j are external data, with
no corresponding variables in L. -/
variable {V : Type w} [Nonempty V] (E : V → V → Prop) (M : Set V) (j : V → M)

/-- Transitivity in the ambient membership relation. -/
def transitiveTarget : Prop :=
  ∀ ⦃x y : V⦄, E x y → y ∈ M → x ∈ M

/-- One instance, with parameters transported along j. Quantifiers on
the right range over the whole target, including points outside the image. -/
def elementaryInstance {n : ℕ} (φ : TupleForm n) : Prop :=
  letI : Nonempty M := Nonempty.map j inferInstance
  ∀ s : Fin n → V, satisfies E φ s ↔
    satisfies (fun x y : M => E x.val y.val) φ (j ∘ s)

/-- The graph on a must itself be an ambient set. -/
def setRestrictionAt (a : V) : Prop :=
  ∃ g : V, satisfies E (functionGraph false true) (fun b => if b then a else g) ∧
    ∀ x : V, E x a →
      satisfies E (eval none (some false) (some true))
        (fun i => i.elim g (fun b => if b then (j x).val else x))

/-- The scheme is indexed in Lean by finite formulas, never by a set
of codes inside V. Reverse arguments can take the individual clauses above. -/
def classEmbedding : Prop :=
  transitiveTarget E M ∧ (∀ a : V, setRestrictionAt E M j a) ∧
    ∀ {n : ℕ} (φ : TupleForm n), elementaryInstance E M j φ

/-- The ordinal test is internal to V, even for nonstandard V. -/
def criticalPoint (κ : V) : Prop :=
  satisfies E (ordinal ()) (fun _ => κ) ∧ (j κ).val ≠ κ ∧
    ∀ α : V, E α κ → (j α).val = α

/-- A fixed defining formula for the ambient graph, with explicit parameters.
In particular a single parameter can be the generating ultrafilter. -/
def definesClassMap {n : ℕ} (φ : BinaryForm (Fin n)) (p : Fin n → V) : Prop :=
  ∀ x y : V, satisfies E φ (fun i => i.elim x (fun k => k.elim y p)) ↔ (j x).val = y

/-- Forward interface with the permitted parameters specified by the caller. -/
def definableClassEmbedding {n : ℕ} (p : Fin n → V) : Prop :=
  classEmbedding E M j ∧ ∃ φ : BinaryForm (Fin n), definesClassMap E M j φ p

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def transitiveTarget_type := ∀ {V : Type w}, (V → V → Prop) → Set V → Prop
def elementaryInstance_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → ∀ {n : ℕ}, TupleForm n → Prop
def setRestrictionAt_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → V → Prop
def classEmbedding_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → Prop
def criticalPoint_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → V → Prop
def definesClassMap_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → ∀ {n : ℕ}, BinaryForm (Fin n) → (Fin n → V) → Prop
def definableClassEmbedding_type := ∀ {V : Type w} [Nonempty V], (V → V → Prop) → ∀ (M : Set V), (V → M) → ∀ {n : ℕ}, (Fin n → V) → Prop
end Specs.JointFoundations.FND02
