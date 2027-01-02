import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Logic.Small.Basic
import Mathlib.Order.WellFounded

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u v
namespace PC2D1.FND06.BranchLimit

/-- Index by position in the increasing enumeration of the branch. -/
structure Chain where
  M : ℕ → Type u
  inhabitedStage : ∀ i, Nonempty (M i)
  E : ∀ i, M i → M i → Prop
  j : ∀ {i k}, i ≤ k → M i → M k
  refl : ∀ i (x : M i), j le_rfl x = x
  comp : ∀ {i k l} (h : i ≤ k) (g : k ≤ l) x, j g (j h x) = j (h.trans g) x
  elem : ∀ {i k} (h : i ≤ k), @SetTheory.elementary _ _ (inhabitedStage i)
    (inhabitedStage k) (E i) (E k) (j h)

namespace Chain
variable (C : Chain.{u})
instance stage (i : ℕ) : Nonempty (C.M i) := C.inhabitedStage i
abbrev Tag := Σ i, C.M i
def later (R : ∀ i, C.M i → C.M i → Prop) (a b : C.Tag) :=
  ∃ (k : ℕ) (h : a.1 ≤ k) (g : b.1 ≤ k), R k (C.j h a.2) (C.j g b.2)
def same := C.later (fun _ => Eq)
def Limit := Quot C.same
def tag (a : C.Tag) : C.Limit := Quot.mk C.same a
def ι (i : ℕ) (x : C.M i) := C.tag ⟨i,x⟩
instance : Nonempty C.Limit := (C.stage 0).map (C.ι 0)
def edge (x y : C.Limit) :=
  ∃ a b, C.tag a = x ∧ C.tag b = y ∧ C.later C.E a b

def labels : Prop :=
  ∃ (m : ℕ → ℕ) (h : StrictMono m), (∀ k, ∃ i, k ≤ m i) ∧
    ∃ a : ∀ i, C.M (m i), (∀ i, isOrdSet (C.E (m i)) (a i)) ∧
      ∀ i, C.E (m (i+1)) (a (i+1)) (C.j (h (Nat.lt_succ_self i)).le (a i))

/-- At class size, small means representable in the designated set universe. -/
def SetLike {A : Type u} (R : A → A → Prop) := ∀ x, Small.{v} {y // R y x}
def graph {A B : Type u} (f : A → B) (s : Set A) : Set (A × B) :=
  {p | p.1 ∈ s ∧ f p.1 = p.2}
end Chain

namespace Expected
open Chain

def quotient : Prop := ∀ C : Chain.{u},
  Equivalence C.same ∧
  (∀ a b, C.tag a = C.tag b ↔ C.same a b) ∧
  (∀ a b, C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b) ∧
  (∀ {i k} (h : i ≤ k) x, C.ι k (C.j h x) = C.ι i x) ∧
  ∀ i, Function.Injective (C.ι i)

def truth : Prop := ∀ C : Chain.{u},
  (∀ i, SetTheory.elementary (C.E i) C.edge (C.ι i)) ∧
  ∀ {n} (p : TupleForm n) (a : Fin n → C.Tag) (k) (h : ∀ i, (a i).1 ≤ k),
    Core.satisfies C.edge p (C.tag ∘ a) ↔
    Core.satisfies (C.E k) p (fun i => C.j (h i) (a i).2)

def members : Prop := ∀ C : Chain.{u},
  (∀ i x y, C.edge y (C.ι i x) ↔
    ∃ (k : ℕ) (h : i ≤ k) (z : C.M k), C.E k z (C.j h x) ∧ C.ι k z = y) ∧
  ((∀ i, SetLike.{u,v} (C.E i)) → SetLike.{u,v} C.edge) ∧
  ∀ i (s : Set (C.M i)), Small.{v} s →
    Small.{v} (graph (C.ι i) s) ∧ ∀ k (h : i ≤ k), Small.{v} (graph (C.j h) s)

/-- Internal coding on any ambient set of inputs. For the limit map at i
use tag coordinates (i,x), with i fixed and variable coordinate x. -/
def codes : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop), SetTheory.models E Core.ZF →
  ∀ {n} (p : BinaryForm (Fin n)) (v : Fin n → A) (s : A),
    (∀ x, E x s → ∃! y, instanceRel E p v x y) →
    (∃ f, graphOn E f s ∧ ∀ x y, graphValue E f x y ↔ E x s ∧ instanceRel E p v x y) ∧
    ∃ b, ∀ y, E y b ↔ ∃ x, E x s ∧ instanceRel E p v x y

def descent : Prop := ∀ C : Chain.{u},
  (∀ i, SetTheory.models (C.E i) Core.ZF) → (¬ WellFounded C.edge ↔ C.labels)

def obstruction : Prop := ∀ C : Chain.{u}, C.labels → ¬ WellFounded C.edge

/-- Restriction of the map to limit representatives, with ambient stage name t. -/
def tagCodes : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop), SetTheory.models E Core.ZF →
  ∀ t s, ∃ f, graphOn E f s ∧ ∀ x z, graphValue E f x z ↔ E x s ∧ kuratowski E t x z

/-- I indexes the tail, with t decoding to stage k. A uniform definition
of the image of x is enough, including a lookup in a set-coded table.
The ambient set B consists exactly of the tagged member representatives. -/
def memberCodes : Prop :=
  ∀ (C : Chain.{u}) {A : Type v} [Nonempty A] (E : A → A → Prop),
    SetTheory.models E Core.ZF →
  ∀ (enc : ∀ k, C.M k → A),
    (∀ k, Function.Injective (enc k)) →
    (∀ k x y, E y (enc k x) ↔ ∃ z, C.E k z x ∧ enc k z = y) →
  ∀ i (x : C.M i) (I : A) (stageOf : {t // E t I} → {k // i ≤ k}),
    Function.Surjective stageOf →
  ∀ {n} (p : BinaryForm (Fin n)) (v : Fin n → A),
    (∀ (t : {t // E t I}) y, instanceRel E p v t.val y ↔
      y = enc (stageOf t).val (C.j (stageOf t).property x)) →
    ∃ B, (∀ w, E w B ↔ ∃ (t : {t // E t I}) (z : C.M (stageOf t).val),
      C.E (stageOf t).val z (C.j (stageOf t).property x) ∧
      kuratowski E t.val (enc (stageOf t).val z) w) ∧
    ∀ y, C.edge y (C.ι i x) ↔ ∃ (t : {t // E t I}) (z : C.M (stageOf t).val) (w : A),
      E w B ∧ kuratowski E t.val (enc (stageOf t).val z) w ∧ C.ι (stageOf t).val z = y

end Expected
end PC2D1.FND06.BranchLimit

namespace PC2D1.FND06.BranchLimit
open Core.Omega
/-- Positions in the increasing enumeration of the branch, in ambient ω. -/
structure Clock {A : Type u} (R : A → A → Prop) where
  o : A
  omega : leastInductive R o
  I : Type u
  ord : LinearOrder I
  val : I ≃ {x // R x o}
  lt : ∀ i j, i < j ↔ R (val i).val (val j).val

attribute [instance] Clock.ord
variable {A : Type u} {R : A → A → Prop}
namespace Clock
abbrev num (W : Clock R) (i : W.I) := (W.val i).val
def Coded (W : Clock R) (f : W.I → A) :=
  ∃ g, graphOn R g W.o ∧ ∀ i, graphValue R g (W.num i) (f i)
def Next (W : Clock R) (i j : W.I) := nextSet R (W.num i) (W.num j)
end Clock

variable [Nonempty A]
/-- Uniform definitions from the branch parameters. Map slots in order
from innermost are output, input, target stage, source stage. -/
structure Branch (W : Clock R) where
  S : W.I → Set A
  ne : ∀ i, Nonempty (S i)
  trans : ∀ i x, x ∈ S i → ∀ y, R y x → y ∈ S i
  j : ∀ {i k}, i ≤ k → S i → S k
  refl : ∀ i (x : S i), j le_rfl x = x
  comp : ∀ {i k l} (h : i ≤ k) (g : k ≤ l) x, j g (j h x) = j (h.trans g) x
  elem : ∀ {i k} (h : i ≤ k), @SetTheory.elementary _ _ (ne i) (ne k)
    (fun x y : S i => R x.val y.val) (fun x y : S k => R x.val y.val) (j h)
  n : ℕ
  params : Fin n → A
  dom : BinaryForm (Fin n)
  maps : BinaryForm (Option (Option (Fin n)))
  domain : ∀ i y, instanceRel R dom params (W.num i) y ↔ y ∈ S i
  mapDef : ∀ {i k} (h : i ≤ k) (x : S i) y,
    Core.satisfies R maps (fun a => a.elim y fun b => b.elim x.val fun c =>
      c.elim (W.num k) fun d => d.elim (W.num i) params) ↔ y = (j h x).val

variable {W : Clock R}
namespace Branch
variable (C : Branch W)
abbrev M (i : W.I) := C.S i
abbrev E (i : W.I) (x y : C.M i) := R x.val y.val
instance stage (i) : Nonempty (C.M i) := C.ne i
abbrev Tag := Σ i, C.M i
def later (P : ∀ i, C.M i → C.M i → Prop) (a b : C.Tag) :=
  ∃ (k : W.I) (h : a.1 ≤ k) (g : b.1 ≤ k), P k (C.j h a.2) (C.j g b.2)
def same := C.later (fun _ => Eq)
def Limit := Quot C.same
def tag (a : C.Tag) : C.Limit := Quot.mk C.same a
def ι (i : W.I) (x : C.M i) := C.tag ⟨i,x⟩
instance : Nonempty C.Limit := by
  obtain ⟨z,h,_⟩ := W.omega.1.1
  exact (C.stage (W.val.symm ⟨z,h⟩)).map (C.ι _)
def edge (x y : C.Limit) :=
  ∃ a b, C.tag a = x ∧ C.tag b = y ∧ C.later C.E a b

/-- A sequence of representatives is coded by its two coordinate graphs. -/
def Bad : Prop :=
  ∃ (s : W.I → W.I) (x : ∀ i, C.M (s i)), W.Coded (W.num ∘ s) ∧
    W.Coded (fun i => (x i).val) ∧
    ∀ i j, W.Next i j → C.edge (C.ι (s j) (x j)) (C.ι (s i) (x i))

def Labels : Prop :=
  ∃ (m : W.I → W.I) (h : StrictMono m) (a : ∀ i, C.M (m i)),
    (∀ k, ∃ i, k ≤ m i) ∧ W.Coded (W.num ∘ m) ∧ W.Coded (fun i => (a i).val) ∧
    (∀ i, isOrdSet (C.E (m i)) (a i)) ∧
    ∀ i j, W.Next i j → ∀ g : m i ≤ m j, C.E (m j) (a j) (C.j g (a i))
end Branch

namespace Expected
def clockExists : Prop := ∀ {A : Type u} [Nonempty A] (R : A → A → Prop),
  modelsZF R → ∀ o, leastInductive R o → ∃ W : Clock R, W.o = o
def branchTruth : Prop := ∀ {A : Type u} [Nonempty A] {R : A → A → Prop}
    {W : Clock R} (C : Branch W),
  Equivalence C.same ∧
  (∀ a b, C.tag a = C.tag b ↔ C.same a b) ∧
  (∀ a b, C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b) ∧
  (∀ {i k} (h : i ≤ k) x, C.ι k (C.j h x) = C.ι i x) ∧
  (∀ i, Function.Injective (C.ι i)) ∧
  (∀ i, SetTheory.elementary (C.E i) C.edge (C.ι i)) ∧
  ∀ {n} (p : TupleForm n) (a : Fin n → C.Tag) (k) (h : ∀ i, (a i).1 ≤ k),
    Core.satisfies C.edge p (C.tag ∘ a) ↔
    Core.satisfies (C.E k) p (fun i => C.j (h i) (a i).2)

def branchSets : Prop := ∀ {A : Type u} [Nonempty A] {R : A → A → Prop},
  modelsZF R → ∀ {W : Clock R} (C : Branch W) (i : W.I),
  (∀ s, (∀ x, R x s → x ∈ C.S i) → ∀ k (h : i ≤ k),
    ∃ f, graphOn R f s ∧ ∀ x : C.M i, R x.val s → graphValue R f x.val (C.j h x).val) ∧
  ∀ x : C.M i, ∃ B,
    (∀ w, R w B ↔ ∃ (k : W.I) (h : i ≤ k) (z : C.M k),
      C.E k z (C.j h x) ∧ kuratowski R (W.num k) z.val w) ∧
    ∀ y, C.edge y (C.ι i x) ↔ ∃ (k : W.I) (z : C.M k) (w : A),
      R w B ∧ kuratowski R (W.num k) z.val w ∧ C.ι k z = y

def branchDescent : Prop := ∀ {A : Type u} [Nonempty A] {R : A → A → Prop},
  modelsZF R → ∀ {W : Clock R} (C : Branch W),
    (∀ i, modelsZF (C.E i)) → (C.Bad ↔ C.Labels)
def branchObstruction : Prop := ∀ {A : Type u} [Nonempty A] {R : A → A → Prop}
    {W : Clock R} (C : Branch W), C.Labels → C.Bad
end Expected
end PC2D1.FND06.BranchLimit

namespace PC2D1.FND06.BranchLimit
variable {A : Type u} {R : A → A → Prop}

/-- Binary structures over the full ambient clock. No definability requirement
on the family or the maps is needed for the common-stage tests. -/
structure CodedChain (W : Clock R) where
  S : W.I → SetTheory.SetStructure R
  j : ∀ {i k}, i ≤ k → {x // R x (S i).domain} → {x // R x (S k).domain}
  refl : ∀ i (x : {x // R x (S i).domain}), j le_rfl x = x
  comp : ∀ {i k l} (h : i ≤ k) (g : k ≤ l) x, j g (j h x) = j (h.trans g) x
  elem : ∀ {i k} (h : i ≤ k) {n} (p : TupleForm n) s,
    SetTheory.codedTruth (S i) p s ↔ SetTheory.codedTruth (S k) p (j h ∘ s)

variable {W : Clock R}
namespace CodedChain
variable (C : CodedChain W)
abbrev M (i : W.I) := {x // R x (C.S i).domain}
abbrev E (i : W.I) (x y : C.M i) := graphValue R (C.S i).edges x.val y.val
instance stage (i) : Nonempty (C.M i) := by
  by_contra h
  exact (C.S i).valid.1 fun x hx => h ⟨⟨x,hx⟩⟩
abbrev Tag := Σ i, C.M i
def later (P : ∀ i, C.M i → C.M i → Prop) (a b : C.Tag) :=
  ∃ (k : W.I) (h : a.1 ≤ k) (g : b.1 ≤ k), P k (C.j h a.2) (C.j g b.2)
def same := C.later (fun _ => Eq)
def Limit := Quot C.same
def tag (a : C.Tag) : C.Limit := Quot.mk C.same a
def ι (i : W.I) (x : C.M i) := C.tag ⟨i,x⟩
instance : Nonempty C.Limit := by
  obtain ⟨z,h,_⟩ := W.omega.1.1
  exact (C.stage (W.val.symm ⟨z,h⟩)).map (C.ι _)
def edge (x y : C.Limit) :=
  ∃ a b, C.tag a = x ∧ C.tag b = y ∧ C.later C.E a b

end CodedChain

namespace Expected
def codedTruthLimit : Prop := ∀ {A : Type u} {R : A → A → Prop}
    {W : Clock R} (C : CodedChain W),
  Equivalence C.same ∧
  (∀ a b, C.tag a = C.tag b ↔ C.same a b) ∧
  (∀ a b, C.edge (C.tag a) (C.tag b) ↔ C.later C.E a b) ∧
  (∀ {i k} (h : i ≤ k) x, C.ι k (C.j h x) = C.ι i x) ∧
  (∀ i, Function.Injective (C.ι i)) ∧
  (∀ i, SetTheory.elementary (C.E i) C.edge (C.ι i)) ∧
  ∀ {n} (p : TupleForm n) (a : Fin n → C.Tag) (k) (h : ∀ i, (a i).1 ≤ k),
    Core.satisfies C.edge p (C.tag ∘ a) ↔
    SetTheory.codedTruth (C.S k) p (fun i => C.j (h i) (a i).2)

end Expected
end PC2D1.FND06.BranchLimit
