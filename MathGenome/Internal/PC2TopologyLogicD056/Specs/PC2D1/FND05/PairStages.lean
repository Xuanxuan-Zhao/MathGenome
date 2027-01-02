import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.PairStages
open FND04.PairData Oracle StageApprox Enumeration
noncomputable section

abbrev Node := List Bool
abbrev Book := List (Node × ℕ × ℕ)
abbrev Entries := List (ℕ × ℕ)
abbrev Data := Book × Entries
abbrev PathData := Node × Book

def first (n : ℕ) (p : ℕ → Bool) : Option ℕ :=
  (List.range n).foldr (fun i r => cond (p i) (some i) r) none

def peak {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun i r => max (f i) r) 0

def side (n : ℕ) := decide (n / 2 % 2 = 1)
def pool (a : Node) (x : ℕ) := decide (fstT x = Encodable.encode a)

def member (l : Entries) (i : Bool) (x : ℕ) : Bool :=
  l.foldr (fun a r => ((side a.1 == i) && decide (a.2 = x)) || r) false

def oracleSet (l : Entries) (i : Bool) : Set ℕ := {x | member l i x = true}

def readBook (b : Book) (a : Node) := (b.lookup a).getD (0,0)

def index (n : ℕ) (i : Bool) := cond i (sndT (n / 2)) (fstT (n / 2))
def trial (s : ℕ) (l : Entries) (n x : ℕ) (i : Bool) :=
  simulate (index n i) (full (oracleSet l i)) x s

def good (s : ℕ) (l : Entries) (n x : ℕ) : Bool :=
  (output (trial s l n x false)).isSome &&
  decide (output (trial s l n x false) = output (trial s l n x true))

def agreesTo (s : ℕ) (l : Entries) (n h : ℕ) :=
  !(first (h+1) (fun x => !(good s l n x))).isSome

def uses (s : ℕ) (l : Entries) (n h : ℕ) :=
  peak (List.range (h+1)) fun x =>
    max (use (trial s l n x false).2) (use (trial s l n x true).2)

def visit (s : ℕ) (d : Data) (n : ℕ) (q : PathData) : PathData :=
  let v := readBook d.1 q.1
  if n % 2 = 0 then
    if agreesTo s d.2 n v.1 then
      (q.1 ++ [false], (q.1,v.1+1,max v.2 (uses s d.2 n v.1)) :: q.2)
    else (q.1 ++ [true],q.2)
  else (q.1 ++ [false],q.2)

def walk (s : ℕ) (d : Data) : ℕ → PathData
  | 0 => ([],d.1)
  | n+1 => visit s d n (walk s d n)

/-- At a right turn of b, protect the parent and its whole left subtree. -/
def protect (a b : Node) :=
  (first b.length fun j =>
    decide (b[j]? = some true) && decide (a.take j = b.take j) &&
      (decide (a.length = j) || decide (a[j]? = some false))).isSome

def bound (book : Book) (b : Node) :=
  peak book fun r => cond (protect r.1 b) (readBook book r.1).2 0

def qualifies (s n r x : ℕ) :=
  decide (r < x) && decide (BoundedRun.H (n/4) x s = 1) &&
    decide (BoundedRun.V (n/4) x s = 0)

def witness (s : ℕ) (q : PathData) (n : ℕ) :=
  let b := q.1.take n
  first (s+1) fun x => pool b x && qualifies s n (bound q.2 b) x

def eligible (s : ℕ) (l : Entries) (q : PathData) (n : ℕ) :=
  decide (n % 2 = 1) && !(l.lookup n).isSome && (witness s q n).isSome

def chooseEntry (s : ℕ) (l : Entries) (q : PathData) : Option (ℕ × ℕ) :=
  (first (s+1) (eligible s l q)).bind fun n =>
    (witness s q n).map fun x => (n,x)

def commit (l : Entries) (o : Option (ℕ × ℕ)) : Entries :=
  Option.casesOn o l (fun z => z :: l)

def step (s : ℕ) (d : Data) : Data :=
  let q := walk s d (s+1)
  (q.2,commit d.2 (chooseEntry s d.2 q))

def state : ℕ → Data
  | 0 => ([],[])
  | s+1 => step s (state s)

def path (s : ℕ) := walk s (state s) (s+1)
def action (s : ℕ) := chooseEntry s (state s).2 (path s)
def sets (i : Bool) (s : ℕ) := oracleSet (state s).2 i
def finalSet (i : Bool) := ⋃ s, sets i s
def flag (s n : ℕ) := ((state s).2.lookup n).isSome

namespace Expected
def effective : Prop := Primrec state ∧ Primrec path ∧ Primrec action ∧
  Primrec₂ readBook ∧ Primrec₂ protect ∧ Primrec₂ bound ∧ Primrec₂ pool ∧
  Primrec (fun p : ℕ × Entries × ℕ × ℕ × Bool =>
    trial p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∧
  ∀ i, Presentation (sets i) (finalSet i) ∧ CE (finalSet i)

def pools : Prop := (∀ a r, ∃ x > r, pool a x = true) ∧
  ∀ a b x, pool a x = true → pool b x = true → a = b

def agreement : Prop := ∀ s l n h,
  (agreesTo s l n h = true ↔ ∀ x ≤ h, ∃ y, ∀ i,
    phiStage (index n i) (oracleSet l i) x s = some y) ∧
  ∀ r, uses s l n h ≤ r ↔ ∀ x ≤ h, ∀ i,
    use (stage (index n i) (full (oracleSet l i)) x s).log ≤ r

def rules : Prop := ∀ a b, protect a b = true ↔
  (∃ p t, b = p ++ true :: t ∧ a = p) ∨
  (∃ p t u, b = p ++ true :: t ∧ a = p ++ false :: u)

def exactBound : Prop := ∀ book b r, bound book b ≤ r ↔
  ∀ a, protect a b = true → (readBook book a).2 ≤ r

def updates : Prop := ∀ s n a,
  let q := walk s (state s) n
  let v := readBook (state s).1 q.1
  q.1.length = n ∧
  readBook (walk s (state s) (n+1)).2 a =
    if n % 2 = 0 ∧ agreesTo s (state s).2 n v.1 = true ∧ a = q.1
    then (v.1+1,max v.2 (uses s (state s).2 n v.1))
    else readBook q.2 a

def selection : Prop := ∀ s,
  (action s = none ↔ ∀ n ≤ s, eligible s (state s).2 (path s) n = false) ∧
  ∀ n x, action s = some (n,x) →
    let b := (path s).1.take n
    let r := bound (path s).2 b
    n ≤ s ∧ n % 2 = 1 ∧ flag s n = false ∧
    (∀ m < n, eligible s (state s).2 (path s) m = false) ∧
    x ≤ s ∧ pool b x = true ∧ qualifies s n r x = true ∧
    (∀ y < x, pool b y = true → qualifies s n r y = false) ∧
    (∀ a, protect a b = true → (readBook (state (s+1)).1 a).2 < x) ∧
    (∀ t > s, flag t n = true ∧ x ∈ sets (side n) t) ∧
    (∀ i, sets i (s+1) = if side n = i then insert x (sets i s) else sets i s)
end Expected
end
end PC2D1.FND05.PairStages
