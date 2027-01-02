import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedRun

namespace PC2D1.FND05.Oracle
open PC2D1.FND04.PairData StringCodes
noncomputable section

abbrev Record := BoundedRun.State × Log

def pack (e : ℕ) (z : State) : Record := (BoundedRun.pack e z.cfg, z.log)

def advance (e : ℕ) (a : Answers) (q : Record) : Record :=
  let c := q.1
  let pc := c.2.1
  let w := c.2.2
  if c.1 = 0 then
    if pc < length (fstT e) then
      let n := read (fstT e) pc
      let u := n / 2
      if n % 2 = 0 then
        (if u = 0 then (1,c.2) else BoundedRun.execute u w, q.2)
      else
        let k := read w (fstT u)
        let j := sndT u
        Option.casesOn (a k) ((2,c.2),q.2) fun b =>
          ((0, if b then fstT j else sndT j, w), (k,b) :: q.2)
    else ((2,c.2),q.2)
  else q

def simulate (e : ℕ) (a : Answers) (x : ℕ) : ℕ → Record
  | 0 => pack e (initial x)
  | s+1 => advance e a (simulate e a x s)

def output (q : Record) : Option ℕ :=
  if q.1.1 = 1 then some (read q.1.2.2 0) else none

def replay (l : Log) : Answers := fun k => l.lookup k

def verify (e x s : ℕ) (l : Log) (y : ℕ) : Bool :=
  let q := simulate e (replay l) x s
  decide ((output q, q.2) = (some y, l))

def unionOracle (C : Set Prefix) : Set ℕ := {i | ∃ σ ∈ C, finite σ i = some true}

namespace RunSpec
def correspondence : Prop := ∀ e a x s,
  simulate e a x s = pack e (stage e a x s) ∧ output (simulate e a x s) = bounded e a x s

def uniform : Prop := ∀ {α : Type} [Primcodable α] (a : α → Answers), Primrec₂ a →
  Primrec (fun p : ℕ × α × Record => advance p.1 (a p.2.1) p.2.2) ∧
  Primrec (fun p : ℕ × α × ℕ × ℕ => simulate p.1 (a p.2.1) p.2.2.1 p.2.2.2)

def primitive : Prop :=
  Primrec (fun p : ℕ × Prefix × ℕ × ℕ => phiPrefixStage p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  Primrec decodeTranscript ∧ Primrec₂ transcriptCode ∧
  Primrec (fun p : ℕ × ℕ × ℕ × Log × ℕ => verify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

def exactness : Prop :=
  (∀ s l, decodeTranscript (transcriptCode s l) = (s,l)) ∧
  (∀ e a x s l y, verify e x s l y = true ∧ agrees a l ↔
    bounded e a x s = some y ∧ (stage e a x s).log = l) ∧
  (∀ e a x y, y ∈ eval e a x ↔ ∃ s l, verify e x s l y = true ∧ agrees a l)

def persistence : Prop := ∀ e a b x s, haltsAt e a x s →
  (∀ i, i < use (stage e a x s).log → a i = b i) →
  (∀ t, stage e a x t = stage e b x t) ∧ finish e a x = finish e b x ∧
  eval e a x = eval e b x ∧ runUse e a x = runUse e b x

def chain : Prop := ∀ C : Set Prefix,
  (∀ σ ∈ C, ∀ τ ∈ C, List.IsPrefix σ τ ∨ List.IsPrefix τ σ) →
  (∀ n : ℕ, ∃ σ ∈ C, n ≤ σ.length) → ∀ e x y,
  y ∈ phi e (unionOracle C) x ↔ ∃ σ ∈ C, y ∈ phiPrefix e σ x
end RunSpec
end
end PC2D1.FND05.Oracle
