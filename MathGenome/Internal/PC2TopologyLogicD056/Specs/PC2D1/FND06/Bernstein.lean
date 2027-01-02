import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.Bernstein
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels
universe u
variable {M : Type u}

abbrev Picks (M : Type u) := Bool → M → M → Prop

/-- All earlier current reals have received a color, as have earlier picks. -/
def Free (D : M → Prop) (R : M → M → Prop) (p : Picks M) (t x : M) :=
  D x ∧ ¬ R x t ∧ ∀ s, D s → R s t → ∀ b, ¬ p b s x

def First (R : M → M → Prop) (A : M → Prop) (x : M) :=
  A x ∧ ∀ y, A y → ¬ R y x

def Step (D : M → Prop) (R : M → M → Prop) (good : M → Prop)
    (path : M → M → Prop) (p : Picks M) (t : M) :=
  let A := fun x => Free D R p t x ∧ path t x
  (good t → ∃ x y, First R A x ∧ First R (fun z => A z ∧ z ≠ x) y ∧
    (∀ z, p false t z ↔ z = x) ∧ (∀ z, p true t z ↔ z = y)) ∧
  (¬ good t → ∀ b z, ¬ p b t z)

def Color (D : M → Prop) (p : Picks M) (b : Bool) (x : M) :=
  D x ∧ ((∃ t, D t ∧ p true t x) ↔ b = true)

variable (E : M → M → Prop) (o : M)
def Next (a b : M) := ∀ i, E i b ↔ E i a ∨ i = a

/-- Binary heap indexing, root 1. -/
def Double (a b : M) :=
  ∃ d f, Next E a d ∧ graphOn E f d ∧ graphValue E f a b ∧
    (∀ i, voidSet E i → graphValue E f i a) ∧
    ∀ i j x y, E i a → Next E i j → graphValue E f i x → graphValue E f j y → Next E x y

def Prefix (x n k : M) :=
  ∃ d f, Next E n d ∧ graphOn E f d ∧ graphValue E f n k ∧
    (∀ i, voidSet E i → ∃ j, Next E i j ∧ graphValue E f i j) ∧
    ∀ i j a b, E i n → Next E i j → graphValue E f i a → graphValue E f j b →
      ∃ c, Double E a c ∧ (E i x → Next E c b) ∧ (¬ E i x → c = b)

def Path (t x : M) := ∀ n, E n o → ∃ k, Prefix E x n k ∧ E k t

def Nearby (x y n : M) := ∀ i, E i n → (E i x ↔ E i y)

def ClosedPerfect (K : M → Prop) :=
  (∃ x, K x) ∧ (∀ x, K x → setIncl E x o) ∧
  (∀ x, setIncl E x o → (∀ n, E n o → ∃ y, K y ∧ Nearby E x y n) → K x) ∧
  ∀ x, K x → ∀ n, E n o → ∃ y, K y ∧ y ≠ x ∧ Nearby E x y n

/-- Every coded node lies on a branch, and branches have no isolated points. -/
def Good (t : M) :=
  ClosedPerfect E o (fun x => setIncl E x o ∧ Path E o t x) ∧
  ∀ k, E k t → ∃ x n, setIncl E x o ∧ Path E o t x ∧ E n o ∧ Prefix E x n k

/-- First-order arithmetic in the hereditarily finite presentation.
The oracle slots are r, x, a segment diagram, two pick tables, auxiliary numeral
names and a universally quantified real. -/
inductive Test where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | bit (slot : Fin 7) (i j : ℕ)
  | neg (p : Test)
  | conj (p q : Test)
  | ex (p : Test)

def HF (x : M) := ∃ d n, E x d ∧ (∀ a, E a d → setIncl E a d) ∧ E n o ∧ injectsInto E d n

def Test.holds (V : Fin 7 → M → M → Prop) (s : ℕ → M) : Test → Prop
  | .eq i j => s i = s j
  | .mem i j => E (s i) (s j)
  | .bit a i j => E (s i) o ∧ E (s j) o ∧ V a (s i) (s j)
  | .neg p => ¬ Test.holds V s p
  | .conj p q => Test.holds V s p ∧ Test.holds V s q
  | .ex p => ∃ x, HF E o x ∧ Test.holds V (Nat.casesOn · x s) p

def Matrix (p : Test) (r x d f g a : M) :=
  ∀ y, setIncl E y o →
    Test.holds E o ![fun i _ => E i r, fun i _ => E i x, graphValue E d,
      graphValue E f, graphValue E g, graphValue E a, fun i _ => E i y]
      (fun _ => o) p

def Binary (d : M) := ∀ z, E z d → ∃ i j, E i o ∧ E j o ∧ kuratowski E i j z

def Diagram (E : M → M → Prop) (o d m e : M) :=
  Core.transSet E m ∧ graphOn E e o ∧
    (∀ z, E z m ↔ ∃ n, E n o ∧ graphValue E e n z) ∧
    ∀ i j x y, graphValue E e i x → graphValue E e j y → (graphValue E d i j ↔ E x y)

def ReadRow (E : M → M → Prop) (e t x y : M) :=
  ∃ j k, graphValue E e j x ∧ graphValue E e k y ∧ graphValue E t j k

def Decoded (E : M → M → Prop) (o m e : M) (R : M → M → Prop)
    (b : Bool) (x f g : M) :=
  let p := fun l : Bool => ReadRow E e (if l then g else f)
  (∀ j k u v, graphValue E e j u → graphValue E e k v →
    ∀ l : Bool, graphValue E (if l then g else f) j k ↔
      setIncl E u o ∧ (R u x ∨ u = x) ∧ p l u v) ∧
  (∀ t, E t m → setIncl E t o → R t x ∨ t = x →
    Step (fun z => setIncl E z o ∧ E z m) R (Good E o) (Path E o) p t) ∧
  ((∃ j k, graphValue E e k x ∧ graphValue E g j k) ↔ b = true)

namespace Test
def implies (p q : Test) : Test := .neg (.conj p (.neg q))
def iffTest (p q : Test) : Test := .conj (implies p q) (implies q p)
/-- Slot w holds the model's omega before introducing the new variable. -/
def someNat (w : ℕ) (p : Test) : Test := .ex (.conj (.mem 0 (w+1)) p)
def allNat (w : ℕ) (p : Test) : Test := .neg (someNat w (.neg p))

def push (s : ℕ → M) (a : M) : ℕ → M := fun i => Nat.casesOn i a s

def oracles (E : M → M → Prop) (r x d f g a y : M) : Fin 7 → M → M → Prop :=
  ![fun i _ => E i r, fun i _ => E i x, graphValue E d,
    graphValue E f, graphValue E g, graphValue E a, fun i _ => E i y]

def init (o i j : M) := push (push (fun _ => o) i) j

end Test

variable [Nonempty M]
def Record (P : Programs) (r : M) (R : M → M → Prop) (p : Picks M) (x d f g : M) :=
  ∃ i m e, isOrdSet E i ∧ OrdinalRec.limitAt E i ∧ injectsInto E i o ∧
    level E P false true r i m ∧ E x m ∧ graphOn E e o ∧
    (∀ z, E z m ↔ ∃ n, E n o ∧ graphValue E e n z) ∧
    (∀ j k u v, graphValue E e j u → graphValue E e k v →
      ((graphValue E d j k ↔ E u v) ∧
       ∀ b, graphValue E (if b then g else f) j k ↔
        setIncl E u o ∧ (R u x ∨ u = x) ∧ p b u v)) ∧
    ∀ t, setIncl E t o → R t x ∨ t = x → E t m ∧ ∀ b z, p b t z → E z m

def Result (P : Programs) (r : M) (R : M → M → Prop) (test : Bool → Test) :=
  let D := fun x => setIncl E x o
  ∃ (h : Bool → M) (C : Bool → M),
    let p := fun b => graphValue E (h b)
    (∀ t, D t → Step D R (Good E o) (Path E o) p t) ∧
    (∀ b x, E x (C b) ↔ Color D p b x) ∧
    (∀ K, ClosedPerfect E o (fun x => E x K) → ∀ b, ∃ x, E x K ∧ E x (C b)) ∧
    ∀ b x, D x →
      (E x (C b) ↔ ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
        Binary E o a ∧ Matrix E o (test b) r x d f g a) ∧
      ∀ d f g a, Binary E o d → Binary E o f → Binary E o g → Binary E o a →
        Matrix E o (test b) r x d f g a → Record E o P r R p x d f g

namespace Expected
def bernstein : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)) (test : Bool → Test),
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        let S := relativeL F P r
        Core.innerModel F Core.ZFC S ∧
        (∃ B : Machine F w, B.Laws ∧ B.represents P ∧ B.codeSets) ∧
        ∃ (_ : Nonempty S) (v a : S), v.val = w ∧ a.val = r ∧ InClass F P q c S v a ∧
          Result (sub F S) v P a (At (sub F S) true a c) test
end Expected
end PC2D1.FND06.Bernstein
