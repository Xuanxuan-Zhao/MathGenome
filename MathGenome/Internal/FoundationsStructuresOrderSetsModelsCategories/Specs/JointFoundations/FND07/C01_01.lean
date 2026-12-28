import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Data.Set.Finite.Basic

universe u v
namespace Specs.JointFoundations.FND07

def preorderRelation_iffType : Prop :=
  ∀ {P : Type u} (r : P → P → Prop),
    (∃ o : Preorder P, o.le = r) ↔
    (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z)

def partialOrderRelation_iffType : Prop :=
  ∀ {P : Type u} [Preorder P],
    (∃ o : PartialOrder P, o.le = ((· ≤ ·) : P → P → Prop)) ↔
    (∀ x y : P, x ≤ y → y ≤ x → x = y)

def chainOn_iff_comparableType : Prop :=
  ∀ {P : Type u} [Preorder P] {D : Set P},
    ChainOn D ↔ ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x

def dir_iff_finite_boundsType : Prop :=
  ∀ {P : Type u} [Preorder P] {D : Set P},
    Dir D ↔ ∀ S : Set P, S ⊆ D → S.Finite → ∃ b ∈ D, ∀ a ∈ S, a ≤ b

def dir_of_nonempty_chainType : Prop :=
  ∀ {P : Type u} [Preorder P] {D : Set P},
    D.Nonempty → ChainOn D → Dir D

def injective_of_comparison_iffType : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [Preorder Q] {f : P → Q},
    (∀ x y, f x ≤ f y ↔ x ≤ y) → Function.Injective f

def orderEmbedding_iff_comparisonType : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [Preorder Q] {f : P → Q},
    (∃ e : P ↪o Q, ⇑e = f) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y)

def orderIso_iff_surjective_comparisonType : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] {f : P → Q},
    (∃ e : P ≃o Q, ⇑e = f) ↔ Function.Surjective f ∧ (∀ x y, f x ≤ f y ↔ x ≤ y)

def orderIso_image_isJoinType : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {A : Set P} {p : P}, IsJoin A p → IsJoin (e '' A) (e p)

def orderIso_image_isMeetType : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {A : Set P} {p : P}, IsMeet A p → IsMeet (e '' A) (e p)

end Specs.JointFoundations.FND07
