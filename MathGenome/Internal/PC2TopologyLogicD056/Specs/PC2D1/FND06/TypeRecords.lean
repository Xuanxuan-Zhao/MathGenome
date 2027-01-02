import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PreExtender
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Inaccessible

open JointFoundations.FND02
open PC2D1.FND06.PreExtender
universe u
namespace PC2D1.FND06.TypeRecords

/-- Set constructors in the current universe. -/
structure World (M : Type u) where
  r : M → M → Prop
  pair : M → M → M
  num : ℕ → M
  pairs : ∀ a b, Core.kuratowski r a b (pair a b)
  zero : ∀ a, ¬ r a (num 0)
  succ : ∀ n a, r a (num (n+1)) ↔ r a (num n) ∨ a = num n

variable {M : Type u} (W : World M)

/-- Compute rank on a transitive set containing x, using a set graph. -/
def inV (x η : M) : Prop :=
  IsOrdinal W.r η ∧ ∃ a f, W.r x a ∧ Core.graphOn W.r f a ∧
    (∀ y, W.r y a → ∀ t, W.r t y → W.r t a) ∧
    (∀ y b, Core.graphValue W.r f y b → IsOrdinal W.r b ∧
      ∀ t, W.r t b ↔ ∃ i z, W.r i y ∧ Core.graphValue W.r f i z ∧ (W.r t z ∨ t = z)) ∧
    ∃ b, Core.graphValue W.r f x b ∧ W.r b η

def Domain (κ : M) : Prop :=
  letI : Nonempty M := ⟨κ⟩
  IsOrdinal W.r κ ∧ (∃ o, Core.satisfies W.r (Core.Choice.leastInductive ()) (fun _ => o) ∧
    W.r o κ) ∧ ∀ a, W.r a κ → ∃ b, W.r a b ∧ W.r b κ

def Inacc (κ : M) : Prop :=
  letI : Nonempty M := ⟨κ⟩
  Core.satisfies W.r (Core.stronglyInaccessible ()) (fun _ => κ)

/-- Relational first-order syntax. A binder adds a fresh variable at none. -/
inductive Expr : Type u → Type (u+1)
  | bot {α} : Expr α
  | eq {α} (x y : α) : Expr α
  | mem {α} (x y : α) : Expr α
  | rank {α} (x y : α) : Expr α
  | lower {α} {n m : ℕ} (p : Fin n ↪ Fin m) (w d : α) (x : Fin n → α) : Expr α
  | elastic {α} {n : ℕ} (d k : α) (x : Fin n → α) : Expr α
  | imp {α} (a b : Expr α) : Expr α
  | all {α} (a : Expr (Option α)) : Expr α

inductive Name (M : Type u) (n : ℕ)
  | slot (i : Fin n)
  | delta
  | domain
  | param (x : M)

variable {n m : ℕ}

def nameCode : Name M n → M
  | .slot i => W.pair (W.num 0) (W.num i.val)
  | .delta => W.pair (W.num 1) (W.num 0)
  | .domain => W.pair (W.num 2) (W.num 0)
  | .param x => W.pair (W.num 3) x

def vectorCode : (k : ℕ) → (Fin k → M) → M
  | 0, _ => W.num 0
  | k+1, t => W.pair (t 0) (vectorCode k (fun i => t i.succ))

def code : {α : Type u} → (α → M) → Expr α → M
  | _, _, .bot => W.num 0
  | _, f, .eq x y => W.pair (W.num 1) (W.pair (f x) (f y))
  | _, f, .mem x y => W.pair (W.num 2) (W.pair (f x) (f y))
  | _, f, .rank x y => W.pair (W.num 3) (W.pair (f x) (f y))
  | _, f, .lower (n := i) (m := j) p w d x =>
    W.pair (W.num 4) (W.pair (W.num i) (W.pair (W.num j)
      (W.pair (vectorCode W i (fun a => W.num (p a).val))
        (W.pair (f w) (W.pair (f d) (vectorCode W i (f ∘ x)))))))
  | _, f, .elastic (n := i) d k x =>
    W.pair (W.num 5) (W.pair (W.num i) (W.pair (f d) (W.pair (f k) (vectorCode W i (f ∘ x)))))
  | _, f, .imp a b => W.pair (W.num 6) (W.pair (code f a) (code f b))
  | _, f, .all a => W.pair (W.num 7) (code (fun i => i.elim (W.num 0) (W.pair (W.num 1) ∘ f)) a)

def allowed : {α : Type u} → (α → Prop) → Expr α → Prop
  | _, _, .bot => True
  | _, f, .eq x y | _, f, .mem x y | _, f, .rank x y => f x ∧ f y
  | _, f, .lower _ w d x | _, f, .elastic w d x => f w ∧ f d ∧ ∀ i, f (x i)
  | _, f, .imp a b => allowed f a ∧ allowed f b
  | _, f, .all a => allowed (fun i => i.elim True f) a

def legal (κ : M) (a : Expr (Name M n)) : Prop :=
  allowed (fun v : Name M n => match v with
    | .param x => inV W x κ
    | _ => True) a

/-- Raw fields permit reading an image even if the target has fewer sets.
Record checks the syntax in the universe doing the reading. -/
structure Fields (M : Type u) (n : ℕ) where
  dom : M
  body : M

def pack (a : Fields M n) := W.pair a.dom (W.pair (W.num n) a.body)

/-- Both predicate families are sets of tagged argument lists in M. -/
structure Stage (M : Type u) where
  lower : M
  elastic : M

namespace Internal

def NatCode (i : M) : Prop :=
  letI : Nonempty M := ⟨i⟩
  ∃ o, Core.satisfies W.r (Core.Choice.leastInductive ()) (fun _ => o) ∧ W.r i o

def Succ (i j : M) := ∀ z, W.r z j ↔ W.r z i ∨ z = i

/-- A set of locally justified judgments. All uses descend in a set
argument (list, index, stack or formula), so internal Foundation applies.
The set belongs to M even when the descent is externally ill-founded. -/
def derive (step : (M → M → M → Prop) → M → M → M → Prop) (a b c : M) : Prop :=
  ∃ g : M, let J := fun x y z => W.r (W.pair x (W.pair y z)) g
           J a b c ∧ ∀ x y z, J x y z → step J x y z

/-- Cons lists, including the empty list. -/
def Vec (n t : M) : Prop :=
  derive W (fun J i s _ =>
    (i = W.num 0 ∧ s = W.num 0) ∨
    ∃ j a b, Succ W j i ∧ s = W.pair a b ∧ J j b (W.num 0)) n t (W.num 0)

def Get (t i x : M) : Prop :=
  derive W (fun J s k y => ∃ a b, s = W.pair a b ∧
    ((k = W.num 0 ∧ y = a) ∨ ∃ j, Succ W j k ∧ J b j y)) t i x

def Inj (n m p : M) : Prop :=
  NatCode W n ∧ NatCode W m ∧ Vec W n p ∧
  (∀ i, W.r i n → ∃ j, Get W p i j ∧ W.r j m) ∧
  ∀ i j k, W.r i n → W.r j n → Get W p i k → Get W p j k → i = j

def Tuple (η n x : M) : Prop :=
  NatCode W n ∧ Vec W n x ∧ ∀ i, W.r i n → ∃ y, Get W x i y ∧ inV W y η

def Match (n p x z : M) : Prop :=
  ∀ i, W.r i n → ∃ j y, Get W p i j ∧ Get W x i y ∧ Get W z j y

def L (A : Stage M) (n m p w d x : M) :=
  W.r (W.pair n (W.pair m (W.pair p (W.pair w (W.pair d x))))) A.lower

def D (A : Stage M) (n d k x : M) :=
  W.r (W.pair n (W.pair d (W.pair k x))) A.elastic

/-- A free name and its translated name. The two optional changes are
slot substitution and reinterpreting the distinguished constant. -/
def free (n κ : M) (p l : Option M) (v w : M) : Prop :=
  (∃ i, W.r i n ∧ v = W.pair (W.num 0) i ∧ ∃ j,
    p.elim (j = i) (fun f => Get W f i j) ∧ w = W.pair (W.num 0) j) ∨
  (v = W.pair (W.num 1) (W.num 0) ∧ w = v) ∨
  (v = W.pair (W.num 2) (W.num 0) ∧ w = l.elim v (W.pair (W.num 3))) ∨
  (∃ y, inV W y κ ∧ v = W.pair (W.num 3) y ∧ w = v)

def value (n κ δ x v y : M) : Prop :=
  (∃ i, W.r i n ∧ v = W.pair (W.num 0) i ∧ Get W x i y) ∨
  (v = W.pair (W.num 1) (W.num 0) ∧ y = δ) ∨
  (v = W.pair (W.num 2) (W.num 0) ∧ y = κ) ∨
  (inV W y κ ∧ v = W.pair (W.num 3) y)

/-- Under each binder none denotes the head and some skips it.
When translating syntax, preserve the binder wrappers. -/
def term (eval : Bool) (base : M → M → Prop) : M → M → M → Prop :=
  derive W fun J s v y =>
    (s = W.num 0 ∧ base v y) ∨
    ∃ a b, s = W.pair a b ∧
      ((v = W.num 0 ∧ y = (if eval then a else W.num 0)) ∨
        ∃ i j, v = W.pair (W.num 1) i ∧ J b i j ∧
          y = (if eval then j else W.pair (W.num 1) j))

def args (R : M → M → Prop) (n t u : M) : Prop :=
  Vec W n t ∧ Vec W n u ∧
    ∀ i, W.r i n → ∃ v y, Get W t i v ∧ Get W u i y ∧ R v y

/-- Translate all terms of an atomic formula. The output is either
the renamed atom or an atom with actual arguments for interpretation. -/
def atom (R : M → M → Prop) (c b : M) : Prop :=
  (c = W.num 0 ∧ b = W.num 0) ∨
  (∃ t v w y z, (t = W.num 1 ∨ t = W.num 2 ∨ t = W.num 3) ∧
    c = W.pair t (W.pair v w) ∧ R v y ∧ R w z ∧ b = W.pair t (W.pair y z)) ∨
  (∃ i j p v w x y z u, Inj W i j p ∧
    c = W.pair (W.num 4) (W.pair i (W.pair j (W.pair p (W.pair v (W.pair w x))))) ∧
    R v y ∧ R w z ∧ args W R i x u ∧
    b = W.pair (W.num 4) (W.pair i (W.pair j (W.pair p (W.pair y (W.pair z u)))))) ∨
  (∃ i v w x y z u, NatCode W i ∧
    c = W.pair (W.num 5) (W.pair i (W.pair v (W.pair w x))) ∧
    R v y ∧ R w z ∧ args W R i x u ∧
    b = W.pair (W.num 5) (W.pair i (W.pair y (W.pair z u))))

def rename (n κ : M) (p l : Option M) (c b : M) : Prop :=
  derive W (fun J s f g =>
    atom W (term W false (free W n κ p l) s) f g ∨
    (∃ a d a' d', f = W.pair (W.num 6) (W.pair a d) ∧
      g = W.pair (W.num 6) (W.pair a' d') ∧ J s a a' ∧ J s d d') ∨
    (∃ a a', f = W.pair (W.num 7) a ∧ g = W.pair (W.num 7) a' ∧
      J (W.pair (W.num 0) s) a a')) (W.num 0) c b

def legal (n κ c : M) := rename W n κ none none c c

def holds (A : Stage M) (b : M) : Prop :=
  (∃ t y z, b = W.pair t (W.pair y z) ∧
    ((t = W.num 1 ∧ y = z) ∨ (t = W.num 2 ∧ W.r y z) ∨
      (t = W.num 3 ∧ inV W y z))) ∨
  (∃ a, b = W.pair (W.num 4) a ∧ W.r a A.lower) ∨
  (∃ a, b = W.pair (W.num 5) a ∧ W.r a A.elastic)

/-- Signed satisfaction. Both implication arguments and every instance
of a universal must have a sign in the same internal evaluation table. -/
def truth (A : Stage M) (η n κ δ x c : M) : Prop :=
  let sign := fun (z : M) (P : Prop) => (z = W.num 1 ∧ P) ∨ (z = W.num 0 ∧ ¬ P)
  derive W (fun J s f z =>
    (∃ b, atom W (term W true (value W n κ δ x) s) f b ∧ sign z (holds W A b)) ∨
    (∃ a d i j, f = W.pair (W.num 6) (W.pair a d) ∧ J s a i ∧ J s d j ∧
      sign z (i = W.num 1 → j = W.num 1)) ∨
    (∃ a, f = W.pair (W.num 7) a ∧
      (∀ y, inV W y η → ∃ i, J (W.pair y s) a i) ∧
      sign z (∀ y, inV W y η → J (W.pair y s) a (W.num 1))))
    (W.num 0) c (W.num 1)

def pack (n κ b : M) := W.pair κ (W.pair n b)

def Record (n κ b : M) : Prop :=
  NatCode W n ∧ Domain W κ ∧ ∀ c, W.r c b → legal W n κ c

def completeType (A : M → Stage M) (η n κ δ x : M) : Set M :=
  {c | legal W n κ c ∧ truth W (A η) η n κ δ x c}

def Realizes (A : M → Stage M) (η δ n x κ b : M) : Prop :=
  Domain W κ ∧ W.r κ η ∧ inV W δ η ∧ Tuple W η n x ∧
    {c | W.r c b} = completeType W A η n κ δ x

def slots (n m p κ b : M) : Set M :=
  {c | Inj W n m p ∧ ∃ d, rename W n κ (some p) none c d ∧ W.r d b}

def pr (l n κ b : M) : Set M :=
  {c | Domain W l ∧ ((l = κ ∧ W.r c b) ∨
    (W.r l κ ∧ ∃ d, rename W n l none (some l) c d ∧ W.r d b))}

def labels (n t : M) : Prop :=
  Vec W n t ∧ ∀ i, W.r i n → Get W t i (W.pair (W.num 0) i)

def Elastic (n b : M) : Prop :=
  NatCode W n ∧ ∃ t, labels W n t ∧ W.r (W.pair (W.num 5) (W.pair n
    (W.pair (W.pair (W.num 1) (W.num 0)) (W.pair (W.pair (W.num 2) (W.num 0)) t)))) b

def Lower (n m p τ d κ b : M) : Prop :=
  W.r τ κ ∧ Inj W n m p ∧ ∃ t, labels W n t ∧
    W.r (W.pair (W.num 4) (W.pair n (W.pair m (W.pair p
      (W.pair (W.pair (W.num 3) (pack W m τ d)) (W.pair (W.pair (W.num 1) (W.num 0)) t)))))) b
end Internal

def injectionCode (p : Fin n ↪ Fin m) := vectorCode W n (fun i => W.num (p i).val)

def Record (a : Fields M n) := Internal.Record W (W.num n) a.dom a.body

def truth (η : M) (A : Stage M) : {α : Type u} → (α → M) → Expr α → Prop
  | _, _, .bot => False
  | _, f, .eq x y => f x = f y
  | _, f, .mem x y => W.r (f x) (f y)
  | _, f, .rank x y => inV W (f x) (f y)
  | _, f, .lower (n := i) (m := j) p w d x => Internal.L W A (W.num i) (W.num j) (injectionCode W p) (f w) (f d) (vectorCode W i (f ∘ x))
  | _, f, .elastic (n := i) d k x => Internal.D W A (W.num i) (f d) (f k) (vectorCode W i (f ∘ x))
  | _, f, .imp a b => truth η A f a → truth η A f b
  | _, f, .all a => ∀ y, inV W y η → truth η A (fun v => v.elim y f) a

def assign (κ δ : M) (x : Fin n → M) : Name M n → M
  | .slot i => x i
  | .domain => κ
  | .delta => δ
  | .param y => y

/-- Read displayed syntax by the very same internal predicates used
for arbitrary codes. No quantification over external formulas in a type. -/
def displayedLegal (κ : M) (φ : Expr (Name M n)) :=
  Internal.legal W (W.num n) κ (code W (nameCode W) φ)

def displayedTruth (η : M) (A : Stage M) (κ δ : M) (x : Fin n → M)
    (φ : Expr (Name M n)) :=
  Internal.truth W A η (W.num n) κ δ (vectorCode W n x) (code W (nameCode W) φ)

def completeType (A : M → Stage M) (η κ δ : M) (x : Fin n → M) : Set M :=
  Internal.completeType W A η (W.num n) κ δ (vectorCode W n x)

def Realizes (A : M → Stage M) (η δ : M) (x : Fin n → M) (a : Fields M n) : Prop :=
  Internal.Realizes W A η δ (W.num n) (vectorCode W n x) a.dom a.body

def slots (p : Fin n ↪ Fin m) (a : Fields M m) : Set M :=
  Internal.slots W (W.num n) (W.num m) (injectionCode W p) a.dom a.body

def pr (l : M) (a : Fields M n) : Set M :=
  Internal.pr W l (W.num n) a.dom a.body

def Elastic (a : Fields M n) : Prop :=
  W.r (code W (nameCode W) (.elastic .delta .domain (Name.slot (n := n)))) a.body

def Lower (p : Fin n ↪ Fin m) (w : Fields M m) (a : Fields M n) : Prop :=
  W.r w.dom a.dom ∧
    W.r (code W (nameCode W) (.lower p (.param (pack W w)) .delta Name.slot)) a.body

/-- Short extenders over the current universe, with no change of ground. -/
structure Over (W : World M) where
  B : Base M M
  ambient : B.r = W.r
  ground : B.s = W.r
  cut : B.cut = B.κ
  id : ∀ x, (B.identify x).val = x.val
  E : Extender B

def Rep (κ a f : M) : Prop :=
  Core.graphOn W.r f κ ∧ ∀ i y, Core.graphValue W.r f i y → W.r y a

/-- Membership test on two seeded functions, in predecessor-first order. -/
def seedMem (e : Over W) (f : M) (i : e.B.Lg) (g : M) (j : e.B.Lg) : Prop :=
  ∃ X : e.B.Input,
    (∀ b c : e.B.K, e.B.small.pair b c ∈ X.val ↔
      ∃ x y, Core.graphValue W.r f b.val x ∧ Core.graphValue W.r g c.val y ∧ W.r x y) ∧
    e.B.large.pair i j ∈ e.E.image X

/-- The collapse graph on representatives valued in a transitive set a.
The graph may be restricted to these inputs since all predecessors have
representatives there. Its output on the constant function is i_E(x). -/
def Image (e : Over W) (x y : M) : Prop :=
  ∃ a C, W.r x a ∧ (∀ t, W.r t a → ∀ z, W.r z t → W.r z a) ∧
    (∀ f, Rep W e.B.κ a f → ∀ i : e.B.Lg,
      (∃! b, Core.graphValue W.r C (W.pair f i.val) b) ∧
      ∀ b, Core.graphValue W.r C (W.pair f i.val) b → ∀ z, W.r z b ↔
        ∃ g, Rep W e.B.κ a g ∧ ∃ j : e.B.Lg, seedMem W e g j f i ∧
          Core.graphValue W.r C (W.pair g j.val) z) ∧
    ∃ f, Rep W e.B.κ a f ∧ (∀ t, W.r t e.B.κ → Core.graphValue W.r f t x) ∧
      ∃ i : e.B.Lg, Core.graphValue W.r C (W.pair f i.val) y

/-- A target set belongs to an image of a ground set (bound the range
of a representative). Strength is the first missing-subset level. -/
def ExactStrength (e : Over W) (ρ : M) : Prop :=
  let present := fun z => ∃ x y, Image W e x y ∧ W.r z y
  let subset := fun z α => ∀ t, W.r t z → W.r t α
  IsOrdinal W.r ρ ∧ (∀ α, W.r α ρ → ∀ z, subset z α → present z) ∧
    ∃ z, subset z ρ ∧ ¬ present z

/-- The result has arity n and domain l. Read the image fieldwise,
since ordered pairing and the finite arity are preserved. -/
def Stretch (e : Over W) (l : M) (a : Fields M n) (s : Set M) : Prop :=
  a.dom = e.B.κ ∧ W.r a.dom l ∧ Domain W l ∧
    ∃ k b, Image W e a.dom k ∧ Image W e a.body b ∧ (W.r l k ∨ l = k) ∧
      s = pr W l (⟨k,b⟩ : Fields M n)

namespace Internal

def Stretch (e : Over W) (l n κ b : M) (s : Set M) : Prop :=
  κ = e.B.κ ∧ W.r κ l ∧ Domain W l ∧
    ∃ k d, Image W e κ k ∧ Image W e b d ∧ (W.r l k ∨ l = k) ∧
      s = pr W l n k d

def LowerClause (A : M → Stage M) (η n m p c δ x : M) : Prop :=
  Inj W n m p ∧ Vec W n x ∧ ∃ ν τ b z, W.r ν η ∧ pack W m τ b = c ∧
    Realizes W A ν δ m z τ b ∧ Match W n p x z

def ElasticClause (A : M → Stage M) (η δ κ n x : M) : Prop :=
  Inacc W δ ∧ Inacc W κ ∧ W.r κ δ ∧
  ∃ ζ, Succ W ζ η ∧ inV W δ ζ ∧ Tuple W ζ n x ∧
    ∀ l, Domain W l → W.r κ l → W.r l δ →
      ∃ e : Over W, inV W e.E.graph δ ∧ e.B.κ = κ ∧ W.r l e.B.support ∧
        Inacc W e.B.support ∧ ExactStrength W e e.B.support ∧
        ∃ b, Realizes W A ζ δ n x κ b ∧
          Stretch W e l n κ b (completeType W A ζ n l δ x)
end Internal

def LowerClause (A : M → Stage M) (η : M) (p : Fin n ↪ Fin m)
    (c δ : M) (x : Fin n → M) : Prop :=
  Internal.LowerClause W A η (W.num n) (W.num m) (injectionCode W p) c δ (vectorCode W n x)

def ElasticClause (A : M → Stage M) (η δ κ : M) (x : Fin n → M) : Prop :=
  Internal.ElasticClause W A η δ κ (W.num n) (vectorCode W n x)

/-- The equations range over all internal predicate indices. Existence
and uniform definability belong to D01-09c2. -/
def Hierarchy (A : M → Stage M) : Prop :=
  ∀ η, IsOrdinal W.r η →
    (∀ i j p c δ x, Internal.L W (A η) i j p c δ x ↔
      inV W c η ∧ inV W δ η ∧ Internal.Tuple W η i x ∧
        Internal.LowerClause W A η i j p c δ x) ∧
    (∀ i δ κ x, Internal.D W (A η) i δ κ x ↔
      inV W δ η ∧ inV W κ η ∧ Internal.Tuple W η i x ∧ Internal.ElasticClause W A η δ κ i x)

def Internal.Exceeds (A : {A // Hierarchy W A}) (δ n m p τ d κ b : M) : Prop :=
  W.r κ τ ∧ Inj W n m p ∧ ∃ η ν ξ x z, W.r ν ξ ∧ W.r ξ η ∧
    Realizes W A.val η δ n x κ b ∧ Realizes W A.val ν δ m z τ d ∧ Match W n p x z

def Exceeds (A : {A // Hierarchy W A}) (δ : M) (p : Fin n ↪ Fin m)
    (w : Fields M m) (a : Fields M n) : Prop :=
  Internal.Exceeds W A δ (W.num n) (W.num m) (injectionCode W p) w.dom w.body a.dom a.body

namespace Expected
def WorldType := Type u → Type u
def WorldValue := @PC2D1.FND06.TypeRecords.World
def inVType := ∀ {M : Type u} (_W : World M), M → M → Prop
def inVValue := @PC2D1.FND06.TypeRecords.inV
def DomainType := ∀ {M : Type u} (_W : World M), M → Prop
def DomainValue := @PC2D1.FND06.TypeRecords.Domain
def InaccType := ∀ {M : Type u} (_W : World M), M → Prop
def InaccValue := @PC2D1.FND06.TypeRecords.Inacc
def ExprType := Type u → Type (u+1)
def ExprValue := @PC2D1.FND06.TypeRecords.Expr
def NameType := Type u → ℕ → Type u
def NameValue := @PC2D1.FND06.TypeRecords.Name
def nameCodeType := ∀ {M : Type u} (_W : World M) {n : ℕ}, Name M n → M
def nameCodeValue := @PC2D1.FND06.TypeRecords.nameCode
def vectorCodeType := ∀ {M : Type u} (_W : World M), (k : ℕ) → (Fin k → M) → M
def vectorCodeValue := @PC2D1.FND06.TypeRecords.vectorCode
def codeType := ∀ {M : Type u} (_W : World M), {α : Type u} → (α → M) → Expr α → M
def codeValue := @PC2D1.FND06.TypeRecords.code
def allowedType := ∀ {α : Type u}, (α → Prop) → Expr α → Prop
def allowedValue := @PC2D1.FND06.TypeRecords.allowed
def legalType := ∀ {M : Type u} (_W : World M) {n : ℕ}, M → Expr (Name M n) → Prop
def legalValue := @PC2D1.FND06.TypeRecords.legal
def FieldsType := Type u → ℕ → Type u
def FieldsValue := @PC2D1.FND06.TypeRecords.Fields
def packType := ∀ {M : Type u} (_W : World M) {n : ℕ}, Fields M n → M
def packValue := @PC2D1.FND06.TypeRecords.pack
def RecordType := ∀ {M : Type u} (_W : World M) {n : ℕ}, Fields M n → Prop
def RecordValue := @PC2D1.FND06.TypeRecords.Record
def StageType := Type u → Type u
def StageValue := @PC2D1.FND06.TypeRecords.Stage
def truthType := ∀ {M : Type u} (_W : World M), M → Stage M → ∀ {α : Type u}, (α → M) → Expr α → Prop
def truthValue := @PC2D1.FND06.TypeRecords.truth
def assignType := ∀ {M : Type u} {n : ℕ}, M → M → (Fin n → M) → Name M n → M
def assignValue := @PC2D1.FND06.TypeRecords.assign
def completeTypeType := ∀ {M : Type u} (_W : World M) {n : ℕ}, (M → Stage M) → M → M → M → (Fin n → M) → Set M
def completeTypeValue := @PC2D1.FND06.TypeRecords.completeType
def RealizesType := ∀ {M : Type u} (_W : World M) {n : ℕ}, (M → Stage M) → M → M → (Fin n → M) → Fields M n → Prop
def RealizesValue := @PC2D1.FND06.TypeRecords.Realizes
def slotsType := ∀ {M : Type u} (_W : World M) {n m : ℕ}, (Fin n ↪ Fin m) → Fields M m → Set M
def slotsValue := @PC2D1.FND06.TypeRecords.slots
def prType := ∀ {M : Type u} (_W : World M) {n : ℕ}, M → Fields M n → Set M
def prValue := @PC2D1.FND06.TypeRecords.pr
def ElasticType := ∀ {M : Type u} (_W : World M) {n : ℕ}, Fields M n → Prop
def ElasticValue := @PC2D1.FND06.TypeRecords.Elastic
def LowerType := ∀ {M : Type u} (_W : World M) {n m : ℕ}, (Fin n ↪ Fin m) → Fields M m → Fields M n → Prop
def LowerValue := @PC2D1.FND06.TypeRecords.Lower
def OverType := ∀ {M : Type u} (_W : World M), Type u
def OverValue := @PC2D1.FND06.TypeRecords.Over
def RepType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def RepValue := @PC2D1.FND06.TypeRecords.Rep
def seedMemType := ∀ {M : Type u} (W : World M), ∀ (e : Over W), M → e.B.Lg → M → e.B.Lg → Prop
def seedMemValue := @PC2D1.FND06.TypeRecords.seedMem
def ImageType := ∀ {M : Type u} (W : World M), Over W → M → M → Prop
def ImageValue := @PC2D1.FND06.TypeRecords.Image
def ExactStrengthType := ∀ {M : Type u} (W : World M), Over W → M → Prop
def ExactStrengthValue := @PC2D1.FND06.TypeRecords.ExactStrength
def StretchType := ∀ {M : Type u} (W : World M) {n : ℕ}, Over W → M → Fields M n → Set M → Prop
def StretchValue := @PC2D1.FND06.TypeRecords.Stretch
def LowerClauseType := ∀ {M : Type u} (_W : World M) {n m : ℕ}, (M → Stage M) → M → (Fin n ↪ Fin m) → M → M → (Fin n → M) → Prop
def LowerClauseValue := @PC2D1.FND06.TypeRecords.LowerClause
def ElasticClauseType := ∀ {M : Type u} (_W : World M) {n : ℕ}, (M → Stage M) → M → M → M → (Fin n → M) → Prop
def ElasticClauseValue := @PC2D1.FND06.TypeRecords.ElasticClause
def HierarchyType := ∀ {M : Type u} (_W : World M), (M → Stage M) → Prop
def HierarchyValue := @PC2D1.FND06.TypeRecords.Hierarchy
def ExceedsType := ∀ {M : Type u} (W : World M) {n m : ℕ}, {A // Hierarchy W A} → M → (Fin n ↪ Fin m) → Fields M m → Fields M n → Prop
def ExceedsValue := @PC2D1.FND06.TypeRecords.Exceeds
def InternalNatCodeType := ∀ {M : Type u} (_W : World M), M → Prop
def InternalNatCodeValue := @PC2D1.FND06.TypeRecords.Internal.NatCode
def InternalVecType := ∀ {M : Type u} (_W : World M), M → M → Prop
def InternalVecValue := @PC2D1.FND06.TypeRecords.Internal.Vec
def InternalGetType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def InternalGetValue := @PC2D1.FND06.TypeRecords.Internal.Get
def InternalInjType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def InternalInjValue := @PC2D1.FND06.TypeRecords.Internal.Inj
def InternalTupleType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def InternalTupleValue := @PC2D1.FND06.TypeRecords.Internal.Tuple
def InternalMatchType := ∀ {M : Type u} (_W : World M), M → M → M → M → Prop
def InternalMatchValue := @PC2D1.FND06.TypeRecords.Internal.Match
def InternalpackType := ∀ {M : Type u} (_W : World M), M → M → M → M
def InternalpackValue := @PC2D1.FND06.TypeRecords.Internal.pack
def InternallegalType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def InternallegalValue := @PC2D1.FND06.TypeRecords.Internal.legal
def InternalRecordType := ∀ {M : Type u} (_W : World M), M → M → M → Prop
def InternalRecordValue := @PC2D1.FND06.TypeRecords.Internal.Record
def InternalElasticType := ∀ {M : Type u} (_W : World M), M → M → Prop
def InternalElasticValue := @PC2D1.FND06.TypeRecords.Internal.Elastic
def InternalLowerType := ∀ {M : Type u} (_W : World M), M → M → M → M → M → M → M → Prop
def InternalLowerValue := @PC2D1.FND06.TypeRecords.Internal.Lower
def InternalslotsType := ∀ {M : Type u} (_W : World M), M → M → M → M → M → Set M
def InternalslotsValue := @PC2D1.FND06.TypeRecords.Internal.slots
def InternalprType := ∀ {M : Type u} (_W : World M), M → M → M → M → Set M
def InternalprValue := @PC2D1.FND06.TypeRecords.Internal.pr
def InternalLType := ∀ {M : Type u} (_W : World M), Stage M → M → M → M → M → M → M → Prop
def InternalLValue := @PC2D1.FND06.TypeRecords.Internal.L
def InternalDType := ∀ {M : Type u} (_W : World M), Stage M → M → M → M → M → Prop
def InternalDValue := @PC2D1.FND06.TypeRecords.Internal.D
def InternaltruthType := ∀ {M : Type u} (_W : World M), Stage M → M → M → M → M → M → M → Prop
def InternaltruthValue := @PC2D1.FND06.TypeRecords.Internal.truth
def InternalRealizesType := ∀ {M : Type u} (_W : World M), (M → Stage M) → M → M → M → M → M → M → Prop
def InternalRealizesValue := @PC2D1.FND06.TypeRecords.Internal.Realizes
def InternalcompleteTypeType := ∀ {M : Type u} (_W : World M), (M → Stage M) → M → M → M → M → M → Set M
def InternalcompleteTypeValue := @PC2D1.FND06.TypeRecords.Internal.completeType
def InternalLowerClauseType := ∀ {M : Type u} (_W : World M), (M → Stage M) → M → M → M → M → M → M → M → Prop
def InternalLowerClauseValue := @PC2D1.FND06.TypeRecords.Internal.LowerClause
def InternalElasticClauseType := ∀ {M : Type u} (_W : World M), (M → Stage M) → M → M → M → M → M → Prop
def InternalElasticClauseValue := @PC2D1.FND06.TypeRecords.Internal.ElasticClause
def InternalExceedsType := ∀ {M : Type u} (W : World M), {A // Hierarchy W A} → M → M → M → M → M → M → M → M → Prop
def InternalExceedsValue := @PC2D1.FND06.TypeRecords.Internal.Exceeds
def InternalrenameType := ∀ {M : Type u} (_W : World M), M → M → Option M → Option M → M → M → Prop
def InternalrenameValue := @PC2D1.FND06.TypeRecords.Internal.rename
def InternalStretchType := ∀ {M : Type u} (W : World M), Over W → M → M → M → M → Set M → Prop
def InternalStretchValue := @PC2D1.FND06.TypeRecords.Internal.Stretch
def displayedLegalType := ∀ {M : Type u} (_W : World M), ∀ {n : ℕ}, M → Expr (Name M n) → Prop
def displayedLegalValue := @PC2D1.FND06.TypeRecords.displayedLegal
def displayedTruthType := ∀ {M : Type u} (_W : World M), ∀ {n : ℕ}, M → Stage M → M → M → (Fin n → M) → Expr (Name M n) → Prop
def displayedTruthValue := @PC2D1.FND06.TypeRecords.displayedTruth
end Expected
end PC2D1.FND06.TypeRecords
