import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingConventions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03

universe w u
namespace JointFoundations.FND02.Core.Dense
open Forcing Names Reduction ClassRec ForcingSyntax
variable {A : Type w} (E : A → A → Prop)

structure Emb (P R Q S f : A) : Prop where
  left : isPreorder E P R
  right : isPreorder E Q S
  fn : graphOn E f P
  dst : ∀ {p a}, graphValue E f p a → E a Q
  order : ∀ {p a q b}, graphValue E f p a → graphValue E f q b →
    (stronger E R p q ↔ stronger E S a b)
  below : ∀ {b}, E b Q → ∃ p a, graphValue E f p a ∧ stronger E S a b

def upward (Q S f : A) (G : Set A) : Set A :=
  {b | E b Q ∧ ∃ p ∈ G, ∃ a, graphValue E f p a ∧ stronger E S a b}

def inverseLabels (Q S f g : A) :=
  ∀ p b, graphValue E g p b ↔ E b Q ∧ ∃ a, graphValue E f p a ∧ stronger E S a b

variable [Nonempty A]
def linked (P Q f g : A) (c d : Rel 1) (x y : A) :=
  isName E P x ∧ isName E Q y ∧ (trName E c f x y ∨ trName E d g y x)

def transport (P R Q S f g : A) (c d : Rel 1) :=
  inverseLabels E Q S f g ∧
  translates E P Q (graphValue E f) (trName E c f) ∧
  translates E Q P (fun b p => graphValue E g p b) (trName E d g) ∧
  ∀ C, Atomic.clauses E C P R → Atomic.clauses E C Q S →
    ∀ {α : Type} (φ : Form α) (v w : α → A), (∀ i, linked E P Q f g c d (v i) (w i)) →
    ∀ p a, graphValue E f p a →
      (forces E C P R Set.univ v (parse φ) Fin.elim0 p ↔
       forces E C Q S Set.univ w (parse φ) Fin.elim0 a)

end JointFoundations.FND02.Core.Dense
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Dense JointFoundations.FND02.Core.Reduction
namespace Specs.JointFoundations.FND02.Dense

def ground_type : Prop :=
  ∃ c d : ClassRec.Rel 1, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    modelsZF E → ∀ P R Q S f, Emb E P R Q S f →
    (∀ G, genericOver E P R G → genericOver E Q S (upward E Q S f G) ∧
      back E f (upward E Q S f G) = G) ∧
    (∀ K, genericOver E Q S K → genericOver E P R (back E f K) ∧
      upward E Q S f (back E f K) = K) ∧
    ∃ g, transport E P R Q S f g c d

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M

def paired (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] (P R Q S f : ↥M)
    (G K : ZFSet.{u}) :=
  isGeneric Vmem M P.val R.val G ∧ isGeneric Vmem M Q.val S.val K ∧
  {a : ↥M | a.val ∈ K} = upward (B M) Q S f {p | p.val ∈ G} ∧
  {p : ↥M | p.val ∈ G} = back (B M) f {a | a.val ∈ K} ∧
  (∀ z, (∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ↔
        ∃ y ∈ M, name Vmem N Q.val y ∧ val Vmem N K y z) ∧
  ∀ g c d, transport (B M) P R Q S f g c d →
    ∀ x y : ↥M, linked (B M) P Q f g c d x y →
      ∀ z, val Vmem N G x.val z ↔ val Vmem N K y.val z

def actual_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    (∀ {α : Type} (φ : Form α), ∃ (code : Form (Params α)) (T : Finset L.Sentence),
      (T : L.Theory) ⊆ ZF ∧ ∀ M : ZFSet.{u}, LocalTest.Ground T M → ∀ [Nonempty ↥M],
        forcingConclusion C N φ code M) ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R Q S f : ↥M, Emb (B M) P R Q S f →
    (∀ G, isGeneric Vmem M P.val R.val G → ∃ K, paired N M P R Q S f G K) ∧
    (∀ K, isGeneric Vmem M Q.val S.val K → ∃ G, paired N M P R Q S f G K)

end Specs.JointFoundations.FND02.Dense
