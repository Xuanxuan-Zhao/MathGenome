import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Mixing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ForcingConventions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_03

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.ForcingSyntax
namespace JointFoundations.FND02.Core.TwoStep

abbrev T := Tree (Fin 3)
def two {n} (a b c : Fin n) : T n :=
  let m : T (n+1) := .member (.inr (Fin.last n)) (.inr c.castSucc)
  let e : T (n+1) := .neg (.conj (.neg (.equal (.inr (Fin.last n)) (.inr a.castSucc)))
    (.neg (.equal (.inr (Fin.last n)) (.inr b.castSucc))))
  .neg (.ex (.neg (.conj (.neg (.conj m (.neg e))) (.neg (.conj e (.neg m))))))

/-- Slots 0,1 are the weaker and stronger names. Free slot 0 is the order. -/
def edge : T 2 :=
  .ex (.conj (.member (.inr 2) (.inl 0))
    (.ex (.conj (two 1 1 3) (.ex (.conj (two 1 0 4) (two 3 4 2))))))

def hits : T 0 :=
  .neg (.ex (.conj (.member (.inr 0) (.inl 1))
    (.neg (.ex (.conj (.member (.inr 1) (.inl 1))
      (.conj (.member (.inr 1) (.inl 2)) edge))))))

variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (P R Q S : A)
def below (x y p : A) :=
  forces E C P R Set.univ ![S,Q,Q] edge ![y,x] p

local notation "IN" => test E C.member P R
local notation "LE" => below E C P R Q S
/-- The universal implications of the forced preorder, expanded at all
strengthenings of the greatest condition. Only the restriction to Q is used. -/
structure Factor (t : A) : Prop where
  carrier : isName E P Q
  order : isName E P S
  top : isName E P t
  mem : ∀ p, E p P → IN t Q p
  greatest : ∀ p x, E p P → isName E P x → IN x Q p → LE x t p
  refl : ∀ p x, E p P → isName E P x → IN x Q p → LE x x p
  trans : ∀ p x y z, E p P → isName E P x → isName E P y → isName E P z →
    IN x Q p → IN y Q p → IN z Q p → LE x y p → LE y z p → LE x z p

structure Iteration (B I J : A) : Prop where
  names : ∀ x, E x B → isName E P x
  cover : ∀ p x, E p P → isName E P x → IN x Q p →
    ∃ y, E y B ∧ test E C.equal P R x y p
  cond : ∀ a, E a I ↔ ∃ p x, kuratowski E p x a ∧ E p P ∧ E x B ∧ IN x Q p
  rel : ∀ a b p x q y, E a I → E b I → kuratowski E p x a → kuratowski E q y b →
    (stronger E J a b ↔ stronger E R p q ∧ LE x y p)
  pre : isPreorder E I J
  one : ∃ i, greatest E I J i

def denseName (D p : A) := forces E C P R Set.univ ![S,Q,D] hits Fin.elim0 p

def transfers (B I J : A) :=
  (∀ p x y a b, E a I → E b I → kuratowski E p x a → kuratowski E p y b →
    test E C.equal P R x y p → stronger E J a b ∧ stronger E J b a) ∧
  (∀ D, dense E I J D → ∃ U, isName E P U ∧
    (∀ x p, graphValue E U x p ↔ graphValue E D p x) ∧
    ∀ p, E p P → denseName E C P R Q S U p) ∧
  (∀ D p, isName E P D → E p P → denseName E C P R Q S D p →
    ∃ L, (∀ a, E a L ↔ E a I ∧ ∃ q x, kuratowski E q x a ∧ IN x D q) ∧
      ∀ a q x, E a I → kuratowski E q x a → stronger E R q p → denseBelow E I J L a) ∧
  ∀ p x, E p P → E x B → IN x Q p → ∀ q, E q P → stronger E R q p →
    ∃ a, E a I ∧ kuratowski E q x a

def first (I : A) (K : Set A) : Set A :=
  {p | E p P ∧ ∃ a ∈ K, E a I ∧ ∃ q x, kuratowski E q x a ∧ stronger E R q p}

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
variable (N : Names.Codes) (M : ZFSet.{u}) (P' I : ↥M) (G W : ZFSet.{u})

def extension :=
  ∀ y, y ∈ W ↔ ∃ x ∈ M, name Vmem N P'.val x ∧ val Vmem N G x y

def slice (D : ↥M) (y : ZFSet.{u}) :=
  ∃ p x : ↥M, graphValue (inner Vmem M) D p x ∧ p.val ∈ G ∧ val Vmem N G x.val y

def successive (R' J Q' S' : ↥M) :=
  ∃ U V : ZFSet.{u}, extension N M P' G W ∧ val Vmem N G Q'.val U ∧ val Vmem N G S'.val V ∧
    (∀ D : ↥M, dense (inner Vmem M) I J D →
      ∃ d ∈ W, dense Vmem U V d ∧ ∀ y, y ∈ d ↔ slice N M G D y) ∧
    ∀ H, isGeneric Vmem W U V H → ∃ K, isGeneric Vmem M I.val J.val K ∧
      ∀ a : ↥M, a.val ∈ K ↔ a.val ∈ I.val ∧
        ∃ p x : ↥M, kuratowski (inner Vmem M) p x a ∧ p.val ∈ G ∧
          ∃ y ∈ H, val Vmem N G x.val y

def projected (R' J Q' S' : ↥M) (K : ZFSet.{u}) :=
  ∃ G W U V H : ZFSet.{u}, isGeneric Vmem M P'.val R'.val G ∧
    {p : ↥M | p.val ∈ G} = first (inner Vmem M) P' R' I {a | a.val ∈ K} ∧
    extension N M P' G W ∧ val Vmem N G Q'.val U ∧ val Vmem N G S'.val V ∧
    isGeneric Vmem W U V H ∧ ∀ y, y ∈ H ↔ y ∈ U ∧
      ∃ a : ↥M, a.val ∈ K ∧ ∃ p x : ↥M, kuratowski (inner Vmem M) p x a ∧
        ∃ z, val Vmem N G x.val z ∧ stronger Vmem V z y
end JointFoundations.FND02.Core.TwoStep

namespace Specs.JointFoundations.FND02.TwoStep
open JointFoundations.FND02.Core.TwoStep
def ground_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E → satisfies E choiceAx default →
  ∀ C P R o Q S t, isPreorder E P R → greatest E P R o →
    Core.Mixing.valid E C P R → Factor E C P R Q S t →
    ∀ X, ∃ B I J, (∀ x, E x X → isName E P x → E x B) ∧ Iteration E C P R Q S B I J ∧
      transfers E C P R Q S B I J ∧ ∀ K, genericOver E I J K → genericOver E P R (first E P R I K)

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → satisfies E choiceAx default →
    ∀ (P R o Q S t : ↥M), isForcing E P R o →
      Core.Mixing.valid E C P R ∧ (Factor E C P R Q S t →
      ∀ B I J, Iteration E C P R Q S B I J →
      (∀ G, isGeneric Vmem M P.val R.val G → ∃ W, successive N M P I G W R J Q S) ∧
      ∀ K, isGeneric Vmem M I.val J.val K → projected N M P I R J Q S K)

def actualPreorder_type : Prop :=
  ∃ (C : Atomic.Codes) (N : Names.Codes), laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
    let E := inner Vmem M
    modelsZF E → satisfies E choiceAx default →
    ∀ (P R o Q S t : ↥M), isPreorder E P R → greatest E P R o →
      Core.Mixing.valid E C P R ∧ (Factor E C P R Q S t →
      ∀ B I J, Iteration E C P R Q S B I J →
      (∀ G, isGeneric Vmem M P.val R.val G → ∃ W, successive N M P I G W R J Q S) ∧
      ∀ K, isGeneric Vmem M I.val J.val K → projected N M P I R J Q S K)

def local_type := Reduction.local_type.{u}
end Specs.JointFoundations.FND02.TwoStep
