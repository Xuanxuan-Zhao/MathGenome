import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.SplitStages
open Oracle Enumeration StageApprox
noncomputable section

abbrev History := List (Bool × ℕ)
abbrev Mark := ℕ × ℕ
abbrev Data := History × List Mark

def side (p : ℕ) := decide (p % 2 = 1)
def jump (p : ℕ) := decide (p / 2 % 2 = 1)
def index (p : ℕ) := p / 4
def partSet (l : History) (i : Bool) : Set ℕ := {z | (i,z) ∈ l}
def old (d : Data) (p : ℕ) := d.2.getD p (0,0)

def value (l : History) (p x s : ℕ) :=
  phiStage (index p) (partSet l (side p)) x s
def cost (l : History) (p x s : ℕ) :=
  use (stage (index p) (full (partSet l (side p))) x s).log

/-- First failed comparison (or the cutoff) and maximum use so far. -/
def scan (b : ℕ) (l : History) (p s : ℕ) : ℕ → Mark :=
  Nat.rec (motive := fun _ => Mark) (0,0) fun x a =>
    if a.1 = x ∧ value l p x s = some (characteristic (WStage b s) x)
    then (x+1, max a.2 (cost l p x s)) else a

def update (b s : ℕ) (d : Data) (p : ℕ) : Mark :=
  let a := old d p
  let m := scan b d.1 p s s
  if jump p then
    if a.1 = 0 ∧ (value d.1 p (index p) s).isSome then (1, max a.2 (cost d.1 p (index p) s))
    else a
  else if a.1 < m.1 then (m.1, max a.2 m.2) else a

def topSide (b s : ℕ) (d : Data) (z : ℕ) : ℕ → Option Bool :=
  Nat.rec (motive := fun _ => Option Bool) none fun p a =>
    if a = none ∧ z < (update b s d p).2 then some (side p) else a

def receiver (b s : ℕ) (d : Data) (z : ℕ) :=
  !(topSide b s d z (s+1)).getD true

/-- Stage pair (z,t) offers z exactly when z belongs to the finite
approximation at t. First appearances in this stream need no backlog. -/
def fresh (c s : ℕ) (d : Data) : Prop :=
  s.unpair.1 ∈ WStage c s.unpair.2 ∧
  (false,s.unpair.1) ∉ d.1 ∧ (true,s.unpair.1) ∉ d.1

def injury (c b s : ℕ) (d : Data) (p : ℕ) : Prop :=
  fresh c s d ∧ side p = receiver b s d s.unpair.1 ∧ s.unpair.1 < (update b s d p).2

open scoped Classical in
def step (c b s : ℕ) (d : Data) : Data :=
  (if fresh c s d then (receiver b s d s.unpair.1, s.unpair.1) :: d.1 else d.1,
   (List.range (s+1)).map fun p => if injury c b s d p then (0,0) else update b s d p)

def state (c b : ℕ) : ℕ → Data :=
  Nat.rec (motive := fun _ => Data) ([],[]) (step c b)

def approx (c b : ℕ) (i : Bool) (s : ℕ) := partSet (state c b s).1 i
def piece (c b : ℕ) (i : Bool) := ⋃ s, approx c b i s
def mark (c b s p : ℕ) := update b s (state c b s) p
def reset (c b s p : ℕ) := injury c b s (state c b s) p

open scoped Classical in
def Expected : Prop := ∀ C B, CE C → CE B → ∃ c b, W c = C ∧ W b = B ∧
  Primrec (state c b) ∧ Primrec₂ (mark c b) ∧ PrimrecRel (reset c b) ∧
  Presentation (WStage b) B ∧
  (∀ i, Presentation (approx c b i) (piece c b i) ∧ CE (piece c b i)) ∧
  Disjoint (piece c b false) (piece c b true) ∧
  C = piece c b false ∪ piece c b true ∧
  (∀ s p, old (state c b s) p = (0,0) ∨ p < s) ∧
  (∀ s p, p ≤ s → old (state c b (s+1)) p =
    (if _ : reset c b s p then (0,0) else mark c b s p)) ∧
  (∀ s p, p ≤ s → reset c b s p →
    s.unpair.1 ∈ approx c b (side p) (s+1) ∧
    ∃ q < p, side q ≠ side p ∧ s.unpair.1 < (mark c b s q).2) ∧
  (∀ s p, let a := scan b (state c b s).1 p s s
          a.1 ≤ s ∧ (∀ k ≤ s, k ≤ a.1 ↔ ∀ x < k,
            value (state c b s).1 p x s = some (characteristic (WStage b s) x)) ∧
          (∀ u, a.2 ≤ u ↔ ∀ x < a.1, cost (state c b s).1 p x s ≤ u)) ∧
  (∀ s p t, p ≤ s → s ≤ t → (∀ n, s ≤ n → n < t → ¬reset c b n p) →
    ∀ x y u, Seen (approx c b (side p) s) (index p) x s y u →
    u ≤ (mark c b s p).2 → Seen (approx c b (side p) t) (index p) x t y u)

end
end PC2D1.FND05.SplitStages
