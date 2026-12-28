import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_01
import Mathlib.Data.Fintype.Pi

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open JointFoundations.FND03
universe u v u' v' w
namespace Specs.JointFoundations.FND03.PolyInput
open scoped Classical
noncomputable section

-- some (some b) is data, some none is padding, none is the end block.
abbrev Cell := Option (Option Bool)
def chunk (N : ℕ) (w : Word) : List Cell :=
  w.map (fun b => some (some b)) ++ List.replicate (N-w.length) (some none)
def unpack (l : List Cell) : Word := l.filterMap (fun x => x.join)

-- Unary loop counts. Each iteration of the outer loop consumes a fixed
-- arity, copies the indicated prefix, and fills out the block.
def expand (n N : ℕ) : List ℕ → Word → List Cell
  | [], _ => List.replicate N none
  | m::ms, w => chunk N (w.take (n^m)) ++ expand n N ms (w.drop (n^m))

def pack (r : ℕ) (ms : List ℕ) (w : Word) :=
  let n := (w.takeWhile id).length
  expand n (n^r) (1::0::ms) w

-- Charge a unary power by successive multiplication (repeated addition),
-- including one scan of the factors at each inner iteration.
def powCost (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => powCost n m + (n+1)*(n^m+1)
def expandCost (n N : ℕ) : List ℕ → ℕ
  | [] => N+1
  | m::ms => powCost n m + 6*(n^m+N+1) + expandCost n N ms
def packCost (r : ℕ) (ms : List ℕ) (w : Word) :=
  let n := (w.takeWhile id).length
  w.length + 1 + powCost n r + expandCost n (n^r) (1::0::ms)

/- Instrument the conversions using unary counters and list cursors.
One tick visits one constructor, with a bounded number of tests, pushes
and pops. The arity list and exponents are fixed by the vocabulary.
In particular the encoder doesn't use unit-cost exponentiation. -/
namespace Stream
def addTicks (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (b,1)
  | i+1 => let z := addTicks b i; (z.1+1,z.2+1)
def times (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 => let z := times n i; let a := addTicks z.1 n; (a.1,z.2+a.2)
def power (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | i+1 => let z := power n i; let a := times n z.1; (a.1,z.2+a.2)

def header : Word → ℕ × ℕ
  | true::w => let z := header w; (z.1+1,z.2+1)
  | _ => (0,1)
def fill (c : Cell) (tail : List Cell × ℕ) : ℕ → List Cell × ℕ
  | 0 => (tail.1,tail.2+1)
  | i+1 => let z := fill c tail i; (c::z.1,z.2+1)

-- Read at most m bits. Decrement the free-space counter on every bit.
-- The continuation processes the remaining blocks on the unread suffix.
def copy (next : Word → List Cell × ℕ) : ℕ → ℕ → Word → List Cell × ℕ
  | m+1,N,b::w =>
      let z := copy next m (N-1) w
      (some (some b)::z.1,z.2+1)
  | _,N,w => fill (some none) (next w) N

def blocks (n N : ℕ) : List ℕ → Word → List Cell × ℕ
  | [], _ => fill none ([],0) N
  | m::ms, w =>
      let z := power n m
      let y := copy (blocks n N ms) z.1 N w
      (y.1,z.2+y.2)

def encode (r : ℕ) (ms : List ℕ) (w : Word) :=
  let x := header w
  let y := power x.1 r
  let z := blocks x.1 y.1 (1::0::ms) w
  (z.1,x.2+y.2+z.2)

def decode : List Cell → Word × ℕ
  | [] => ([],0)
  | c::cs =>
    let z := decode cs
    match c.join with
    | some b => (b::z.1,z.2+1)
    | none => (z.1,z.2+1)


end Stream

def streamCost_type : Prop :=
  (∀ r ms w, (Stream.encode r ms w).1 = pack r ms w ∧
    (Stream.encode r ms w).2 ≤ packCost r ms w) ∧
  ∀ l, Stream.decode l = (unpack l,l.length)

def addr {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → ℕ
  | 0, _ => 0
  | k+1, x => (x 0).val * n^k + addr (Fin.tail x)

variable {L : Language.{u,v}} {K : Language.{u',v'}} {d : ℕ}
abbrev Listing (L : Language.{u,v}) (d : ℕ) := Fin d ≃ (Σ k, L.Relations k)
def arities (s : Listing L d) := (List.finRange d).map fun i => (s i).1
def Ample (s : Listing L d) (r : ℕ) := 1 ≤ r ∧ ∀ i, (s i).1 ≤ r

abbrev Data (s : Listing L d) (n : ℕ) := (i : Fin d) → (Fin (s i).1 → Fin n) → Bool
def padded (s : Listing L d) (r n : ℕ) (b : Data s n) : List Cell :=
  chunk (n^r) (List.replicate n true) ++ chunk (n^r) [false] ++
  ((List.finRange d).flatMap fun i => chunk (n^r) ((tableRows n (s i).1).map (b i))) ++
  List.replicate (n^r) none

def Ordered {M : Type w} [K.Structure M] (O : K.Relations 2) {n : ℕ} (e : Fin n ≃ M) :=
  ∀ i j, RelMap O ![e i,e j] ↔ i < j

def lex_type : Prop :=
  ∀ {K : Language.{u',v'}} (O : K.Relations 2) (k : ℕ),
    ∃ (lt succ : K.Formula (Fin k ⊕ Fin k)) (first last : K.Formula (Fin k)),
    ∀ {M : Type w} [K.Structure M] {n : ℕ} (e : Fin n ≃ M), Ordered O e →
    ∀ x y : Fin k → Fin n,
      (lt.Realize (Sum.elim (e ∘ x) (e ∘ y)) ↔ addr x < addr y) ∧
      (succ.Realize (Sum.elim (e ∘ x) (e ∘ y)) ↔ addr x + 1 = addr y) ∧
      (first.Realize (e ∘ x) ↔ addr x = 0) ∧
      (last.Realize (e ∘ x) ↔ addr x + 1 = n^k)

def numbering_type : Prop :=
  ∀ n k : ℕ, ∃ f : (Fin k → Fin n) ≃ Fin (n^k), ∀ x, (f x).val = addr x

def wordFO_type : Prop :=
  ∀ {L : Language.{u,v}} {K : Language.{u',v'}} {d} (s : Listing L d)
    (f : L →ᴸ K) (O : K.Relations 2) (r k : ℕ), Ample s r → r+1 < k →
    ∃ φ : Option Cell → K.Formula (Fin k),
    ∀ {M : Type w} [K.Structure M] {n : ℕ}, d+3 ≤ n → ∀ e : Fin n ≃ M, Ordered O e →
    ∀ b : Data s n, (∀ i t, b i t = true ↔ RelMap (f.onRelation (s i).2) (e ∘ t)) →
    ∀ x : Fin k → Fin n, ∀ a, (φ a).Realize (e ∘ x) ↔ (padded s r n b)[addr x]? = a

def conversion_type : Prop :=
  ∀ {L : Language.{u,v}} {d} (s : Listing L d) (r : ℕ), Ample s r →
    (∃ c k : ℕ, ∀ w, packCost r (arities s) w ≤ c*(w.length+1)^k) ∧
    (∀ l : List Cell, (unpack l).length ≤ l.length) ∧
    ∀ n (hn : 0 < n) (b : Data s n),
      pack r (arities s) (structureCode_value s n hn b) = padded s r n b ∧
      unpack (padded s r n b) = structureCode_value s n hn b ∧
      (padded s r n b).length = (d+3)*n^r

def loaded (T : Machine) (read : Option Cell → Letter T.a) (l : List Cell)
    (p : ℕ → Config T) :=
  p 0 = ⟨T.start,0,fun i => read l[i]?⟩ ∧ ∀ t, step_value T (p t) (p (t+1))

def simulation_type : Prop :=
  ∀ {L : Language.{u,v}} {d} (s : Listing L d) (T : Machine), polyTime_value T →
  ∃ (r k N : ℕ) (U : Machine) (read : Option Cell → Letter U.a),
    Ample s r ∧ r+1 < k ∧ d+3 ≤ N ∧ read none = 0 ∧
    (deterministic_value T → deterministic_value U) ∧
    ∀ n (hn : 0 < n), N ≤ n → ∀ b : Data s n,
      (padded s r n b).length < n^k ∧
      (∀ p, loaded U read (padded s r n b) p →
        (∃ t < n^k, halting_value U (p t)) ∧ ∀ t, (p t).pos < n^k) ∧
      (accepts_value T (structureCode_value s n hn b) ↔
        ∃ p, loaded U read (padded s r n b) p ∧ (p (n^k-1)).state = 0)

def exceptions_type : Prop :=
  ∀ {L : Language.{u,v}} [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d} (s : Listing L d) (N : ℕ) (P : Word → Prop),
    ∃ φ : L.Sentence, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M],
      M ⊨ φ ↔ ∃ n < N, ∃ e : Fin n ≃ M, P (relationCode_value L s e)
end
end Specs.JointFoundations.FND03.PolyInput
