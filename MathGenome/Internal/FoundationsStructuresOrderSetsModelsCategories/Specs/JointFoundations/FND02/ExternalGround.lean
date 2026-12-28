import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AmbientSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Forcing
universe u
local notation "E" => (fun x y : ZFSet => x ∈ y)
local notation "Eₘ" M:max => (fun x y : ↥(M : ZFSet) => Subtype.val x ∈ Subtype.val y)
namespace Specs.JointFoundations.FND02.ExternalGround

def ambientConsequence_type : Prop :=
  ∀ {α : Type} (p : Form α), Core.entails Core.ZFC p → ∀ v : α → ZFSet.{u}, truth E p v

def guarded_type : Prop :=
  ∀ (M : ZFSet.{u}) {α : Type} (p : Form α) (s : α → M),
  truth E (translate (Core.mem none (some none)) some p) (fun i => i.elim M (Subtype.val ∘ s)) ↔
  truth (Eₘ M) p s

def finiteGround_type : Prop :=
  ∀ (T : L.Theory) {α : Type} (ps : List (Form α)), (∀ p ∈ ps, Core.entails T p) →
  ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ ∀ (M : ZFSet.{u}) [Nonempty ↥M],
    (∀ σ ∈ S, truth E (translate (Core.mem none (some none)) some σ)
      (fun i => i.elim M (Subtype.val ∘ (default : Empty → M)))) →
    ∀ p ∈ ps, ∀ v : α → M, truth (Eₘ M) p v

def subsets_type : Prop :=
  ∀ (A : ZFSet.{u}) (s : Set ZFSet.{u}), s ⊆ A.toSet ↔ ∃ b : ZFSet.{u}, incl E b A ∧ b.toSet = s

def pairs_type : Prop :=
  ∀ x y z : ZFSet.{u}, kuratowski E x y z ↔ z = ZFSet.pair x y

def values_type : Prop :=
  ∀ f x y : ZFSet.{u}, graphValue E f x y ↔ ZFSet.pair x y ∈ f

def relations_type : Prop :=
  ∀ (A B : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop), ∃ R : ZFSet.{u}, R ⊆ A.prod B ∧
  ∀ x y, graphValue E R x y ↔ x ∈ A ∧ y ∈ B ∧ r x y

def products_type : Prop :=
  ∀ a b p : ZFSet.{u}, isProduct E a b p ↔ p = a.prod b

def functions_type : Prop :=
  ∀ f a : ZFSet.{u}, graphOn E f a ↔
  ∃ g : ↥a → ZFSet.{u}, f = ZFSet.range (fun i : ↥a => ZFSet.pair i.val (g i))

def countability_type : Prop :=
  ∀ A : ZFSet.{u}, atMostCountable E A ↔ Countable ↥A

def groundSubset_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ a b : ↥M, incl (Eₘ M) a b ↔ a.val ⊆ b.val

def groundPair_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ x y z : ↥M, kuratowski (Eₘ M) x y z ↔ z.val = ZFSet.pair x.val y.val

def groundValue_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ f x y : ↥M, graphValue (Eₘ M) f x y ↔ ZFSet.pair x.val y.val ∈ f.val

def groundFunction_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ f a : ↥M, graphOn (Eₘ M) f a ↔ graphOn E f.val a.val

def groundProduct_type : Prop :=
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet E M → truth (Eₘ M) Core.pairingAx default →
  ∀ a b p : ↥M, isProduct (Eₘ M) a b p ↔ p.val = a.val.prod b.val

def groundPoset_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ P R one : ↥M,
  isForcing (Eₘ M) P R one ↔ isForcing E P.val R.val one.val

def groundDense_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ P R D : ↥M,
  dense (Eₘ M) P R D ↔ dense E P.val R.val D.val

def groundFilter_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ (P R : ↥M) (G : ZFSet.{u}) (_ : G ⊆ P.val),
  filterOn (Eₘ M) P R {x | x.val ∈ G} ↔ isFilter E P.val R.val G

def groundGeneric_type : Prop :=
  ∀ (M : ZFSet.{u}), transSet E M → ∀ (P R : ↥M) (G : ZFSet.{u}) (_ : G ⊆ P.val),
  genericOver (Eₘ M) P R {x | x.val ∈ G} ↔ isGeneric E M P.val R.val G

end Specs.JointFoundations.FND02.ExternalGround
