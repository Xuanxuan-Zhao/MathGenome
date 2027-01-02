import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PreExtender
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion

open JointFoundations.FND02 FirstOrder.Language
open PC2D1.FND06.PreExtender
universe u v w
namespace PC2D1.FND06.ExtenderTruth
noncomputable section
variable {M : Type u} {Q : Type v} {B : Base M Q}

def ground (x : B.K) : Q := (B.identify x).val

/-- Local instances on the tuple domain. The first block of free variables
ranges over the decoded coordinates, the second over fixed set parameters.
Choice is on the coded domain, so its output must be an actual graph of Q. -/
structure Fragment (B : Base M Q) : Prop where
  separate : ∀ {n : ℕ} {α : Type} [Finite α] (p : Form (Fin (n+1) ⊕ α)) (a : α → Q),
    ∃ d, (∀ z, B.s z d → B.s z B.cut) ∧ ∀ t : Fin (n+1) → B.K,
      B.s (ground (tuple B.small.pair n t)) d ↔
      Core.truth B.s p (Sum.elim (ground ∘ t) a)
  select : ∀ {n : ℕ} {α : Type} [Finite α] (p : Form (Option (Fin (n+1) ⊕ α))) (a : α → Q),
    let R := fun (t : Fin (n+1) → B.K) (y : Q) =>
      Core.truth B.s p (fun j => j.elim y (Sum.elim (ground ∘ t) a))
    (∀ t, ∃ y, R t y) → ∃ d f, Core.graphOn B.s f B.cut ∧
      ∀ t, ∃ y, B.s y d ∧ Core.graphValue B.s f (ground (tuple B.small.pair n t)) y ∧ R t y

abbrev Fn (B : Base M Q) := {f // Core.graphOn B.s f B.cut}
abbrev Rep (B : Base M Q) := Fn B × B.Lg
def value (f : Fn B) (i : B.K) : Q :=
  (f.property.1.2 _ (B.identify i).property).choose
def atWorld (x : Rep B) (w : B.Lg → B.K) := value x.1 (w x.2)

def Test (E : Short B) {n : ℕ} (A : (Fin n → B.K) → Prop) (a : Fin n → B.Lg) :=
  ∃ D, B.Maps E.image n A D ∧ D a

def atom (E : Short B) (r : Q → Q → Prop) (x y : Rep B) :=
  Test E (fun t : Fin 2 → B.K => r (value x.1 (t 0)) (value y.1 (t 1))) ![x.2,y.2]

def scott (E : Short B) (rank : Rep B → Ordinal.{w}) (x : Rep B) : Set (Rep B) :=
  {y | atom E Eq x y ∧ ∀ z, atom E Eq x z → rank y ≤ rank z}

abbrev Ult (E : Short B) (rank : Rep B → Ordinal.{w}) := Set.range (scott E rank)
def name (E : Short B) (rank : Rep B → Ordinal.{w}) (x : Rep B) : Ult E rank :=
  ⟨_,x,rfl⟩
def edge (E : Short B) (rank : Rep B → Ordinal.{w}) (x y : Ult E rank) :=
  ∃ a ∈ x.val, ∃ b ∈ y.val, atom E B.s a b

structure Laws (E : Short B) (rank : Rep B → Ordinal.{w}) : Prop where
  inhabited : ∀ x, (scott E rank x).Nonempty
  equal : ∀ x y, name E rank x = name E rank y ↔ atom E Eq x y
  member : ∀ x y, edge E rank (name E rank x) (name E rank y) ↔ atom E B.s x y
  los : ∀ {n} (p : TupleForm n) (x : Fin n → Rep B),
    Core.truth (edge E rank) p (name E rank ∘ x) ↔
    Test E (fun t => Core.truth B.s p (fun i => value (x i).1 (t i))) (Prod.snd ∘ x)
  embedding : ∃ (c : Q → Fn B) (j : Q → Ult E rank),
    (∀ q i, value (c q) i = q) ∧ (∀ q a, j q = name E rank (c q,a)) ∧
    (letI : Nonempty Q := ⟨B.cut⟩
     letI : Nonempty (Ult E rank) := ⟨j B.cut⟩
     SetTheory.elementary B.s (edge E rank) j) ∧
    ∀ A : Set Q, ∃ G : Set (Q × Set (Rep B)), ∀ q z, (q,z) ∈ G ↔ q ∈ A ∧ z = (j q).val

def expected : Prop := ∀ {M : Type u} {Q : Type v} {B : Base M Q},
  Fragment B → ∀ (E : Short B) (rank : Rep B → Ordinal.{w}), Laws E rank
end
end PC2D1.FND06.ExtenderTruth

namespace PC2D1.FND06.ExtenderTruth
noncomputable section
variable {M : Type u} {B : Base M M}

structure UniverseBase (B : Base M M) : Prop where
  rel : B.s = B.r
  cut : B.cut = B.κ
  coord : ∀ i : B.K, ground i = i.val

def pairCode (x : Rep B) (p : M) := Core.kuratowski B.r x.1.val x.2.val p

def CodedOn (r : M → M → Prop) (A : M) (f : M → M) :=
  ∃ g, Core.graphOn r g A ∧ ∀ x y, Core.graphValue r g x y ↔ r x A ∧ y = f x

def ClassCodes (E : Short B) (rank : Rep B → Ordinal.{w}) :=
  ∃ (R : M → M → Prop) (code : Ult E rank → M) (c : M → Fn B) (j : M → Ult E rank),
    Core.Rank.ranks B.r R ∧ Function.Injective code ∧
    (∀ x : Rep B, ∃ z,
      (∃ y p, atom E Eq x y ∧ pairCode y p ∧ R p z) ∧
      (∀ y p t, atom E Eq x y → pairCode y p → R p t → ¬ B.r t z) ∧
      ∀ p, B.r p (code (name E rank x)) ↔
        (∃ y, atom E Eq x y ∧ pairCode y p) ∧ R p z) ∧
    (∀ q i, value (c q) i = q) ∧ (∀ q a, j q = name E rank (c q,a)) ∧
    (letI : Nonempty M := ⟨B.cut⟩
     letI : Nonempty (Ult E rank) := ⟨j B.cut⟩
     SetTheory.elementary B.s (edge E rank) j) ∧
    (∀ A, CodedOn B.r A (code ∘ j)) ∧
    ∀ A, (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) →
      ∃ g, Core.graphOn B.r g A ∧ ∀ p y, Core.graphValue B.r g p y ↔
        B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = code (name E rank x)

def classExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ (E : Short B) (g : M), Graph E g →
    Fragment B ∧ ∀ rank : Rep B → Ordinal.{w}, Laws E rank ∧ ClassCodes E rank
end
end PC2D1.FND06.ExtenderTruth

namespace PC2D1.FND06.ExtenderTruth
open Reflection
noncomputable section
variable {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q}

/-- An ambient presentation of the domain, membership and the identification
of small coordinates. No extender parameter is required inside Q. -/
structure Presentation (B : Base M Q) where
  enc : Q → M
  inj : Function.Injective enc
  domain : D B.r (fun s : Unit → M => ∃ q, enc q = s ())
  mem : Def₂ B.r (fun x y => ∃ a b, enc a = x ∧ enc b = y ∧ B.s a b)
  coord : Def₂ B.r (fun x y => ∃ i : B.K, i.val = x ∧ enc (ground i) = y)

def ambientPair (P : Presentation B) (x : Rep B) (p : M) :=
  Core.kuratowski B.r (P.enc x.1.val) x.2.val p

def AmbientCodes (P : Presentation B) (E : Short B) (rank : Rep B → Ordinal.{w}) :=
  ∃ (R : M → M → Prop) (code : Ult E rank → M) (c : Q → Fn B) (j : Q → Ult E rank),
    Core.Rank.ranks B.r R ∧ Function.Injective code ∧
    (∀ x : Rep B, ∃ z,
      (∃ y p, atom E Eq x y ∧ ambientPair P y p ∧ R p z) ∧
      (∀ y p t, atom E Eq x y → ambientPair P y p → R p t → ¬ B.r t z) ∧
      ∀ p, B.r p (code (name E rank x)) ↔
        (∃ y, atom E Eq x y ∧ ambientPair P y p) ∧ R p z) ∧
    (∀ q i, value (c q) i = q) ∧ (∀ q a, j q = name E rank (c q,a)) ∧
    (letI : Nonempty Q := ⟨B.cut⟩
     letI : Nonempty (Ult E rank) := ⟨j B.cut⟩
     SetTheory.elementary B.s (edge E rank) j) ∧
    (∀ A, (∀ p, B.r p A → ∃ q, P.enc q = p) →
      ∃ g, Core.graphOn B.r g A ∧ ∀ p y, Core.graphValue B.r g p y ↔
        B.r p A ∧ ∃ q, P.enc q = p ∧ y = code (j q)) ∧
    ∀ A, (∀ p, B.r p A → ∃ x : Rep B, ambientPair P x p) →
      ∃ g, Core.graphOn B.r g A ∧ ∀ p y, Core.graphValue B.r g p y ↔
        B.r p A ∧ ∃ x : Rep B, ambientPair P x p ∧ y = code (name E rank x)

def ambientExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {Q : Type v} {B : Base M Q} (P : Presentation B),
    SetTheory.models B.r Core.ZF → Fragment B → ∀ (E : Short B) (g : M), Graph E g →
    ∀ rank : Rep B → Ordinal.{w}, Laws E rank ∧ AmbientCodes P E rank
end
end PC2D1.FND06.ExtenderTruth
