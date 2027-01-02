import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates

universe u v
namespace PC2D1.FND06.InternalCertificateChecks
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible LevelCertificates LevelCertificates.Internal

/-- Two number sorts, the second for addresses of finite strings. -/
structure Language (N : Type u) (T : Type v) where
  A : Ops N
  lt : N → N → Prop
  valid : N → N → Prop
  width : N → N
  len : T → N
  read : T → N → Option N
  nil : T
  snoc : T → N → T

structure Diagram (N : Type u) (T : Type v) where
  dom : N → Prop
  edge : N → N → Prop
  idx : N → Prop
  stageBit : N → N → Prop
  pred : N → Prop
  numeral : N → N → Prop
  before : N → N → Prop
  sectionBit : N → N → N → T → Prop
  answer : N → N → T → N → T → Prop

variable {N : Type u} {T : Type v} (L : Language N T) (B : Diagram N T)

def Language.contains (t : T) (b : N) := ∃ j, L.read t j = some b

open scoped Classical
noncomputable section
def Language.free (a : N) (v : T) (i : N) :=
  if i = L.A.zero then a else (L.read v (L.A.pred i)).getD a

def Language.lookup (a : N) (v h : T) (x b : N) :=
  ∃ j, (L.A.pair L.A.zero j = x ∧ L.free a v j = b) ∨
    (L.A.pair (L.A.succ j) L.A.zero = x ∧ L.read h j = some b)

def Language.diff (R : N → N → Prop) (v w : T) :=
  ∃ i, L.lt i (L.len v) ∧ L.lt i (L.len w) ∧
    (∀ j, L.lt j i → L.read v j = L.read w j) ∧
    ∃ a b, L.read v i = some a ∧ L.read w i = some b ∧ R a b

def Language.prior (R : N → N → Prop) (k : N) (v : T) (l : N) (w : T) :=
  L.lt k l ∨ (k = l ∧ (L.lt (L.len v) (L.len w) ∨
    (L.len v = L.len w ∧ L.diff R v w)))

namespace Diagram
def index (j : N) := B.dom j ∧ B.idx j
def stage (j n : N) := B.index j ∧ B.dom n ∧ B.stageBit j n
def time (j l : N) := B.index j ∧ B.index l ∧ B.edge j l
def member (x n : N) := B.dom x ∧ B.edge x n
def next (j l : N) := ∀ k, B.dom k → (B.edge k l ↔ B.edge k j ∨ k = j)
def shape :=
  (∀ x y, B.dom x → B.dom y → (∀ z, B.member z x ↔ B.member z y) → x = y) ∧
  (∀ j x, B.index j → B.member x j → B.index x) ∧
  (∀ j l, B.index j → B.index l → j = l ∨ B.edge j l ∨ B.edge l j) ∧
  (∀ j l k, B.time j l → B.time l k → B.time j k) ∧
  (∀ j, B.index j → ∃ l, B.time j l) ∧
  (∀ j, B.index j → ∃ n, B.stage j n) ∧
  (∀ j n d, B.stage j n → B.stage j d → n = d) ∧
  (∀ x, B.dom x → ∃ j n, B.stage j n ∧ B.edge x n)

def numeric (r : N → Prop) :=
  (∀ x k, B.numeral x k ↔ B.dom x ∧
    (∀ y, B.member y x ↔ ∃ j, L.lt j k ∧ B.numeral y j) ∧
    (∀ j, L.lt j k → ∃ y, B.member y x ∧ B.numeral y j)) ∧
  ∀ x, B.dom x → (B.pred x ↔ ∃ k, B.numeral x k ∧ r k)

def legal (n c : N) (v : T) :=
  L.valid L.A.zero c ∧ ¬ L.lt (L.A.succ (L.len v)) (L.width c) ∧
    ∀ b, L.contains v b → B.member b n

def recursion :=
  (∀ j n, B.stage j n → (¬ ∃ k, B.index k ∧ B.next k j) →
    ∀ x, B.member x n ↔ ∃ k s, B.time k j ∧ B.stage k s ∧ B.member x s) ∧
  (∀ j l n d, B.stage j n → B.stage l d → B.next j l →
    (∀ y, B.dom y → (B.edge y d ↔ ∃ c v, B.sectionBit n y c v)) ∧
    (∀ c v, B.legal L n c v → ∃ y, B.member y d ∧ B.sectionBit n y c v))

def below (n x y : N) := B.edge x n ∧ B.edge y n ∧ B.before x y
def minimal (n x k : N) (v : T) :=
  B.sectionBit n x k v ∧ ∀ l u, B.sectionBit n x l u → ¬ L.prior (B.below n) l u k v
def compareNew (n x y : N) :=
  ∃ k v l u, B.minimal L n x k v ∧ B.minimal L n y l u ∧ L.prior (B.below n) k v l u
def advance (n x y : N) :=
  (B.edge x n ∧ (¬ B.edge y n ∨ B.before x y)) ∨
  (¬ B.edge x n ∧ ¬ B.edge y n ∧ ¬ x = y ∧ B.compareNew L n x y)
def birth :=
  ∀ j l n d, B.dom j → B.dom l → B.dom n → B.dom d →
    B.idx j → B.idx l → B.next j l → B.stageBit j n → B.stageBit l d →
    ∀ x y, B.dom x → B.dom y → B.edge x d → B.edge y d →
      (B.before x y ↔ B.advance L n x y)

def clause (n a : N) (v h : T) (t x y : N) (p q : Prop) (allP : N → Prop) :=
  (∃ b d, B.dom b ∧ B.dom d ∧ L.lookup a v h x b ∧ L.lookup a v h y d ∧
    ((t = L.A.num 0 ∧ b = d) ∨ (t = L.A.num 1 ∧ B.edge b d))) ∨
  (t = L.A.num 2 ∧ ∃ b, B.dom b ∧ B.pred b ∧ L.lookup a v h x b) ∨
  (t = L.A.num 3 ∧ (p → q)) ∨
  (t = L.A.num 4 ∧ ∀ b, B.dom b → B.edge b n → allP b)

def honest :=
  ∀ n a v c h, B.answer n a v c h ↔ L.valid (L.len h) c ∧
    ∃ t x y, L.A.mkNode t x y = c ∧
      B.clause L n a v h t x y (B.answer n a v x h) (B.answer n a v y h)
        (fun b => B.answer n a v x (L.snoc h b))

def sections :=
  ∀ n y c v, B.dom n → B.dom y → (B.sectionBit n y c v ↔
    L.valid L.A.zero c ∧ ¬ L.lt (L.A.succ (L.len v)) (L.width c) ∧
    (∀ b, L.contains v b → B.dom b ∧ B.edge b n) ∧
    ∀ a, B.dom a → (B.edge a y ↔ B.edge a n ∧ B.answer n a v c L.nil))

def tests (r : N → Prop) :=
  B.shape ∧ B.recursion L ∧ B.numeric L r ∧ B.birth L ∧ B.honest L ∧ B.sections L
end Diagram

def standard : Language ℕ Env :=
  ⟨natOps, Nat.lt, Codes.valid true, Codes.run .width 0 0, List.length,
    fun v i => v[i]?, [], fun v b => v ++ [b]⟩

open LevelCertificates.Birth LevelCertificates.Certificate LevelCertificates.TruthBits
def pages (z : RealCode) : Diagram ℕ Env :=
  let w := page z 0
  ⟨dom w, edge w, fun j => bit w (.indexOf j), fun j n => bit w (.levelAt j n),
    fun x => bit w (.predicate x), fun x k => page z 2 (Nat.pair x k),
    lt w, sectionBit w, answers (page z 1)⟩

def Expected.agreement : Prop := ∀ r z, (pages z).tests standard r ↔ Certificate.tests r z

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
local notation "I" => Num E o

/-- Internal string coding by iterated successor of pairs. The internal
bijection fixes both operations even at nonstandard lengths. -/
structure Strings (D : Machine E o) where
  len : I → I
  read : I → I → Option I
  graph : M
  domain : M
  strings : ∀ t, E t domain ↔ ∃ k, E k o ∧ finiteSeq E o k t
  inj : Injection E domain o graph
  onto : ∀ i : I, ∃ t, graphValue E graph t i.val
  length : ∀ (i : I) t, graphValue E graph t i.val → finiteSeq E o (len i).val t
  lookup : ∀ (i j b : I) t, graphValue E graph t i.val →
    (read i j = some b ↔ graphValue E t j.val b.val)
  zero : graphValue E graph D.ops.zero.val D.ops.zero.val
  append : ∀ (i b : I) t s, graphValue E graph t i.val →
    (graphValue E graph s (D.ops.succ (D.ops.pair i b)).val ↔ appended E t (len i).val b.val s)

def language (D : Machine E o) (S : Strings D) : Language I I :=
  ⟨D.ops, fun i j => E i.val j.val, D.accepts true, width D, S.len, S.read,
    D.ops.zero, fun i b => D.ops.succ (D.ops.pair i b)⟩

def decode (D : Machine E o) (w : M) : Diagram I I :=
  let z := D.ops.zero
  let row := fun (j : ℕ) a b c k t => E (address D (D.ops.num j) a b c k t).val w
  ⟨fun x => row 0 x z z z z, fun x y => row 1 x y z z z,
   fun x => row 2 x z z z z, fun j n => row 5 j n z z z,
   fun x => row 3 x z z z z, fun x k => row 4 x z k z z,
   fun x y => row 6 x y z z z, fun n x c v => row 10 n x c z v,
   fun n a v c h => row 12 n a c h v⟩

def Founded (E : M → M → Prop) (o : M) (B : Diagram (Num E o) (Num E o)) :=
  ∀ s, setIncl E s o → (∀ x : Num E o, E x.val s → B.index x) →
    (∃ x : Num E o, E x.val s) →
      ∃ x : Num E o, E x.val s ∧ ∀ y : Num E o, E y.val s → ¬ B.time y x

def Copy (P : Programs) (c : Form (Fin 3)) (r i m : M) (B : Diagram I I) :=
  ∃ f, Injection E m o f ∧
    (∀ a : I, B.dom a ↔ ∃ x, graphValue E f x a.val) ∧
    ∀ (a : I) x, graphValue E f x a.val →
      (B.idx a ↔ E x i) ∧ (B.pred a ↔ E x r) ∧
      ∀ (b : I) y, graphValue E f y b.val →
        (B.edge a b ↔ E x y) ∧ (B.idx a → (B.stageBit a b ↔ level E P false true r x y)) ∧
        (B.before a b ↔ At E true r c x y)

def Verified (D : Machine E o) (S : Strings D) (r w : M) :=
  setIncl E w o ∧ (decode D w).tests (language D S) (fun k => E k.val r) ∧
    Founded E o (decode D w)

def Result (D : Machine E o) (P : Programs) (c : Form (Fin 3)) (r : M) :=
  ∃ S : Strings D,
    (∀ i m, level E P false true r i m → OrdinalRec.limitAt E i → injectsInto E i o →
      ∃ w, Verified D S r w ∧ Copy P c r i m (decode D w)) ∧
    (∀ w, Verified D S r w → ∃ i m, level E P false true r i m ∧
      (voidSet E i ∨ OrdinalRec.limitAt E i) ∧ injectsInto E i o ∧
      Copy P c r i m (decode D w))

def Expected.bridge : Prop :=
  Internal.Expected.packed.{u} → Internal.Expected.rows.{u} →
  ∃ (P : Programs) (q c : Form (Fin 3)),
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ r, setIncl E r o →
      let S := relativeL E P r
      Core.innerModel E Core.ZFC S ∧
      ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧
        CountableLevels.InClass E P q c S w a ∧
        ∃ D : Machine (sub E S) w, D.Laws ∧ D.represents P ∧ Result D P c a
end
end PC2D1.FND06.InternalCertificateChecks
