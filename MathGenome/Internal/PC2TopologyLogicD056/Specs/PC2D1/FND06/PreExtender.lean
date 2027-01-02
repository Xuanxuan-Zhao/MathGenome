import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory

open JointFoundations.FND02
universe u v
namespace PC2D1.FND06.PreExtender

variable {M : Type u} {Q : Type v}

abbrev Below (r : M → M → Prop) (a : M) := {x // r x a}

def IsOrdinal (r : M → M → Prop) (a : M) : Prop :=
  letI : Nonempty M := ⟨a⟩
  Core.satisfies r (Core.ordinal ()) (fun _ => a)

def Maximum (r : M → M → Prop) (x y z : M) : Prop :=
  (z = x ∧ (y = x ∨ r y x)) ∨ (z = y ∧ r x y)

def PairBefore (r : M → M → Prop) (x y a b : M) : Prop :=
  ∃ s t, Maximum r x y s ∧ Maximum r a b t ∧
    (r s t ∨ (s = t ∧ (r x a ∨ (x = a ∧ r y b))))

/-- The index is an order isomorphism onto the segment. Pairing and
decoding both stay below the segment bound. -/
structure Coding (r : M → M → Prop) (a : M) where
  ord : IsOrdinal r a
  pair : Below r a → Below r a → Below r a
  onto : ∀ z, ∃ x y, pair x y = z
  inj : ∀ x y b c, pair x y = pair b c → x = b ∧ y = c
  order : ∀ x y b c, r (pair x y).val (pair b c).val ↔
    PairBefore r x.val y.val b.val c.val

/-- The ambient pairing has a set graph. On the ground fragment we
use its restriction via the identification, without demanding the
whole graph as an additional set in the fragment. -/
def Coding.coded {r : M → M → Prop} {a : M} (C : Coding r a) : Prop :=
  ∃ g, ∀ p z, Core.graphValue r g p z ↔
    ∃ x y, Core.kuratowski r x.val y.val p ∧ (C.pair x y).val = z

def tuple {X : Type u} (p : X → X → X) :
    (n : ℕ) → (Fin (n+1) → X) → X
  | 0, t => t 0
  | n+1, t => p (tuple p n (fun i => t i.castSucc)) (t (Fin.last (n+1)))

/-- M is the ambient structure (in particular the model supplying E).
Q has its own membership and need only identify its small ordinals.
The three codings include decoding closure by surjectivity. -/
structure Base (M : Type u) (Q : Type v) where
  r : M → M → Prop
  s : Q → Q → Prop
  κ : M
  support : M
  cut : Q
  lt : r κ support
  small : Coding r κ
  large : Coding r support
  ambientCode : large.coded
  ground : Coding s cut
  incl : ∀ x, r x κ → r x support
  identify : Below r κ ≃ Below s cut
  sameOrder : ∀ x y, s (identify x).val (identify y).val ↔ r x.val y.val
  samePair : ∀ x y, identify (small.pair x y) = ground.pair (identify x) (identify y)
  restrictPair : ∀ x y, (small.pair x y).val =
    (large.pair ⟨x.val, incl _ x.property⟩ ⟨y.val, incl _ y.property⟩).val

namespace Base
variable (B : Base M Q)
abbrev K := Below B.r B.κ
abbrev Lg := Below B.r B.support
def lift (x : B.K) : B.Lg := ⟨x.val, B.incl _ x.property⟩

/-- All and only the subsets represented in Q. Positive arities use
the same subsets via the fixed left-associated bijections. -/
def represented (A : Set B.K) : Prop :=
  ∃ a : Q, (∀ x, B.s x a → B.s x B.cut) ∧
    ∀ x, x ∈ A ↔ B.s (B.identify x).val a

abbrev Input := {A : Set B.K // B.represented A}
abbrev Action := B.Input → Set B.Lg

def Maps (E : B.Action) (n : ℕ) (A : (Fin n → B.K) → Prop)
    (D : (Fin n → B.Lg) → Prop) : Prop :=
  match n with
  | 0 => A Fin.elim0 ↔ D Fin.elim0
  | m+1 => ∃ X : B.Input, (∀ t, A t ↔ tuple B.small.pair m t ∈ X.val) ∧
      ∀ t, D t ↔ tuple B.large.pair m t ∈ E X

/-- Fragment assumptions are indexed by the actual formulas, parameters
and domains used for witnesses. No global replacement or choice schema. -/
def instances (needed : ∀ n : ℕ, BinaryForm (Fin n) → (Fin n → Q) → Q → Prop) : Prop :=
  letI : Nonempty Q := ⟨B.cut⟩
  ∀ n p v a, needed n p v a →
    SetTheory.collectsAt B.s p v a ∧ SetTheory.choosesAt B.s p v a
end Base

def project {X : Type u} (lt : X → X → Prop) {n : ℕ} (i : Fin n)
    (A : (Fin (n+1) → X) → Prop) (t : Fin n → X) : Prop :=
  ∃ z, lt z (t i) ∧ A (Fin.snoc (α := fun _ => X) t z)

def codeGraph {X : Type u} (p : X → X → X) (n : ℕ)
    (t : Fin (n+2) → X) : Prop :=
  tuple p n (fun i => t i.castSucc) = t (Fin.last (n+1))

variable {B : Base M Q}

/-- D01-09a1. Maps expresses both availability in Q and exact image.
Nullary truth values are unchanged. -/
structure Preserves (B : Base M Q) (E : B.Action) : Prop where
  top : ∀ n, B.Maps E n (fun _ => True) (fun _ => True)
  fixed : ∀ a : B.K, B.Maps E 1 (fun t => B.r (t 0).val a.val)
    (fun t => B.r (t 0).val a.val)
  membership : ∀ X : B.Input, ∀ a, B.lift a ∈ E X ↔ a ∈ X.val
  neg : ∀ {n A D}, B.Maps E n A D → B.Maps E n (fun t => ¬ A t) (fun t => ¬ D t)
  inter : ∀ {n A D C F}, B.Maps E n A D → B.Maps E n C F →
    B.Maps E n (fun t => A t ∧ C t) (fun t => D t ∧ F t)
  subst : ∀ {n m A D}, B.Maps E n A D → ∀ f : Fin n → Fin m,
    B.Maps E m (fun t => A (t ∘ f)) (fun t => D (t ∘ f))
  equality : B.Maps E 2 (fun t => t 0 = t 1) (fun t => t 0 = t 1)
  order : B.Maps E 2 (fun t => B.r (t 0).val (t 1).val)
    (fun t => B.r (t 0).val (t 1).val)
  coding : ∀ n, B.Maps E (n+2) (codeGraph B.small.pair n) (codeGraph B.large.pair n)
  bounded : ∀ {n A D}, B.Maps E (n+1) A D → ∀ i : Fin n,
    B.Maps E n (project (fun x y => B.r x.val y.val) i A)
      (project (fun x y => B.r x.val y.val) i D)

structure Short (B : Base M Q) where
  image : B.Action
  laws : Preserves B image

def ExternalComplete (E : Short B) : Prop :=
  ∀ A : ℕ → B.Input,
    (∃ b : ℕ → B.Lg, ∀ n, tuple B.large.pair n (fun i => b i.val) ∈ E.image (A n)) →
    ∃ b : ℕ → B.K, ∀ n, tuple B.small.pair n (fun i => b i.val) ∈ (A n).val

/-- A set in the ambient model representing a subset of the segment. -/
def Names {r : M → M → Prop} {a : M} (x : M) (A : Set (Below r a)) : Prop :=
  (∀ z, r z x → r z a) ∧ ∀ z : Below r a, r z.val x ↔ z ∈ A

/-- The set-sized graph for an extender in M. The argument of each
entry names a relation, independently of its presentation in Q. -/
def Graph (E : Short B) (g : M) : Prop :=
  (∀ X : B.Input, ∃ a d, Names a X.val ∧ Names d (E.image X) ∧
    Core.graphValue B.r g a d) ∧
  ∀ z, B.r z g → ∃ (X : B.Input) (a d : M),
    Names a X.val ∧ Names d (E.image X) ∧ Core.kuratowski B.r a d z

/-- b is the sequence and c its running tuple codes, both sets of M.
Index i carries the code of the first i+1 entries. -/
def Branch {r : M → M → Prop} {a : M} (C : Coding r a)
    (w : M) (test : M → Below r a → Prop) : Prop :=
  ∃ b c, Core.graphOn r b w ∧ Core.graphOn r c w ∧
    ∀ i, r i w → ∃ x y : Below r a,
      Core.graphValue r b i x.val ∧ Core.graphValue r c i y.val ∧ test i y ∧
      ((∀ j, ¬ r j i) → y = x) ∧
      ∀ j, (∀ z, r z i ↔ r z j ∨ z = j) →
        ∃ p : Below r a, Core.graphValue r c j p.val ∧ y = C.pair p x

/-- Completeness in M, quantifying over M's own omega and sequence
graphs. The input sequence consists of the coded subsets of κ. -/
def InternalComplete (E : Short B) : Prop :=
  letI : Nonempty M := ⟨B.κ⟩
  ∃ w, Core.satisfies B.r (Core.Choice.leastInductive ()) (fun _ => w) ∧
    ∀ A, Core.graphOn B.r A w →
      (∀ i, B.r i w → ∃ a, Core.graphValue B.r A i a ∧ ∃ X : B.Input, Names a X.val) →
      Branch B.large w (fun i y => ∃ a, Core.graphValue B.r A i a ∧
        ∃ X : B.Input, Names a X.val ∧ y ∈ E.image X) →
      Branch B.small w (fun i y => ∃ a, Core.graphValue B.r A i a ∧ B.r y.val a)

structure Extender (B : Base M Q) extends Short B where
  graph : M
  codes : Graph toShort graph
  complete : InternalComplete toShort


def Short.critical (_ : Short B) : M := B.κ
def Short.support (_ : Short B) : M := B.support

namespace Expected
def CodingType := ∀ {M : Type u}, (M → M → Prop) → M → Type u
def CodingValue := @PC2D1.FND06.PreExtender.Coding
def tupleType := ∀ {X : Type u}, (X → X → X) → (n : ℕ) → (Fin (n+1) → X) → X
def tupleValue := @PC2D1.FND06.PreExtender.tuple
def BaseType := Type u → Type v → Type (max u v)
def BaseValue := @PC2D1.FND06.PreExtender.Base
def instancesType := ∀ {M : Type u} {Q : Type v}, Base M Q → (∀ n : ℕ, BinaryForm (Fin n) → (Fin n → Q) → Q → Prop) → Prop
def instancesValue := @PC2D1.FND06.PreExtender.Base.instances
def PreservesType := ∀ {M : Type u} {Q : Type v} (B : Base M Q), B.Action → Prop
def PreservesValue := @PC2D1.FND06.PreExtender.Preserves
def ShortType := ∀ {M : Type u} {Q : Type v}, Base M Q → Type u
def ShortValue := @PC2D1.FND06.PreExtender.Short
def ExtenderType := ∀ {M : Type u} {Q : Type v}, Base M Q → Type u
def ExtenderValue := @PC2D1.FND06.PreExtender.Extender
def criticalType := ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Short B → M
def criticalValue := @PC2D1.FND06.PreExtender.Short.critical
def supportType := ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Short B → M
def supportValue := @PC2D1.FND06.PreExtender.Short.support
def InternalCompleteType := ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Short B → Prop
def InternalCompleteValue := @PC2D1.FND06.PreExtender.InternalComplete
def ExternalCompleteType := ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Short B → Prop
def ExternalCompleteValue := @PC2D1.FND06.PreExtender.ExternalComplete
def GraphType := ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Short B → M → Prop
def GraphValue := @PC2D1.FND06.PreExtender.Graph
end Expected
end PC2D1.FND06.PreExtender
