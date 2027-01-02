import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SeedOrdinal

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v t w z
namespace PC2D1.FND06.DomainCopy
noncomputable section
variable {M : Type u} {Q : Type v} {N : Type t} {B : Base M Q} {C : Base M N}

/-- Identification of common objects, allowing different presentations.
Every predecessor of a common object is common. -/
structure Diagram {X : Type v} {Y : Type t} (s : X → X → Prop) (r : Y → Y → Prop)
    (R : X → Y → Prop) : Prop where
  eq : ∀ {a b x y}, R a b → R x y → (a = x ↔ b = y)
  mem : ∀ {a b x y}, R a b → R x y → (s a x ↔ r b y)
  left : ∀ {x y}, R x y → ∀ a, s a x → ∃ b, R a b
  right : ∀ {x y}, R x y → ∀ b, r b y → ∃ a, R a b

structure Shared (E : Short B) (F : Short C) (R : Q → N → Prop) where
  k : B.K ≃ C.K
  l : B.Lg ≃ C.Lg
  common : Diagram B.s C.s R
  cut : R B.cut C.cut
  coord : ∀ i, R (ground i) (ground (k i))
  /-- Agreement on binary relation inputs, using each model's tuple codes. -/
  images : ∀ X : B.Input, ∀ Y : C.Input,
    (∀ i j, B.small.pair i j ∈ X.val ↔ C.small.pair (k i) (k j) ∈ Y.val) →
    ∀ a b, B.large.pair a b ∈ E.image X ↔ C.large.pair (l a) (l b) ∈ F.image Y

def Within (f : Fn B) (V : Q) := ∀ i, B.s (value f i) V
def Common (k : B.K ≃ C.K) (R : Q → N → Prop) (V : Q) :=
  ∀ f : Fn B, Within f V → ∃ g : Fn C, ∀ i, R (value f i) (value g (k i))

def Sub (s : Q → Q → Prop) (x V : Q) := ∀ a, s a x → s a V
def Trans (s : Q → Q → Prop) (V : Q) := ∀ x, s x V → Sub s x V

/-- A transitive common rank, together with its boundary objects
(e.g. the ordinal indexing the rank). -/
structure Segment (B : Base M Q) (C : Base M N) (R : Q → N → Prop)
    (V : Q) (W : N) : Prop where
  related : R V W
  trans : Trans B.s V
  trans' : Trans C.s W

/-- The successor stages starting at Vκ. Only upward powerset closure is used. -/
structure Tower (B : Base M Q) (V : ℕ → Q) : Prop where
  start : Sub B.s B.cut (V 0)
  mono : ∀ n, Sub B.s (V n) (V (n+1))
  power : ∀ n x, Sub B.s x (V n) → B.s x (V (n+1))

/-- Limit hierarchy indexed below α. The table is an internal graph.
Regularity is needed only for internal maps on κ. -/
structure LimitRank (B : Base M Q) (α V : Q) where
  stage : Below B.s α → Q
  table : Q
  lookup : ∀ i y, Core.graphValue B.s table i.val y ↔ y = stage i
  cover : ∀ x, B.s x V ↔ ∃ i, B.s x (stage i)
  ordinals : Sub B.s α V
  above : B.s B.cut α
  base : ∀ i, B.s B.cut i.val → Sub B.s B.cut (stage i)
  mono : ∀ i j, B.s i.val j.val → Sub B.s (stage i) (stage j)
  power : ∀ i, ∃ j, ∀ x, Sub B.s x (stage i) → B.s x (stage j)
  regular : ∀ f : Fn B, Within f α → ∃ j : Below B.s α,
    B.s B.cut j.val ∧ Within f j.val

variable {E : Short B} {F : Short C} {R : Q → N → Prop}
def Compared (S : Shared E F R) (V : Q) (W : N)
    (ρ : Rep B → Ordinal.{w}) (σ : Rep C → Ordinal.{z})
    (j : Q → Ult E ρ) (h : N → Ult F σ) :=
  ∃ D, Diagram (edge E ρ) (edge F σ) D ∧
    D (j V) (h W) ∧
    (∀ x y, R x y → Sub B.s x V → Sub C.s y W → D (j x) (h y)) ∧
    (∀ x y, R x y → B.s x V → D (j x) (h y)) ∧
    ∀ (f : Fn B) (g : Fn C), Within f V →
      (∀ i, R (value f i) (value g (S.k i))) →
      ∀ a, D (name E ρ (f,a)) (name F σ (g,S.l a))

def expected : Prop :=
  ∀ {M : Type u} {Q : Type v} {N : Type t} {B : Base M Q} {C : Base M N}
    {E : Short B} {F : Short C} {R : Q → N → Prop} (S : Shared E F R),
    Fragment B → Fragment C →
    ∀ (ρ : Rep B → Ordinal.{w}) (σ : Rep C → Ordinal.{z})
      (c : Q → Fn B) (d : N → Fn C) (j : Q → Ult E ρ) (h : N → Ult F σ),
    (∀ q i, value (c q) i = q) → (∀ q a, j q = name E ρ (c q,a)) →
    (∀ q i, value (d q) i = q) → (∀ q a, h q = name F σ (d q,a)) →
    (∀ V W, Segment B C R V W → Common (B := B) (C := C) S.k R V →
      Common (B := C) (C := B) S.k.symm (flip R) W → Compared S V W ρ σ j h) ∧
    (∀ V W, Tower B V → Tower C W → (∀ n, Segment B C R (V n) (W n)) →
      ∀ n, Compared S (V n) (W n) ρ σ j h) ∧
    (∀ α β V W, LimitRank B α V → LimitRank C β W → R α β →
      Segment B C R V W →
      ∃ D, Diagram (edge E ρ) (edge F σ) D ∧ D (j V) (h W) ∧ D (j α) (h β) ∧
        ∀ x y, R x y → B.s x V → D (j x) (h y))
end
end PC2D1.FND06.DomainCopy
