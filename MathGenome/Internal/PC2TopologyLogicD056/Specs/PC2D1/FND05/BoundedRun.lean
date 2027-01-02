import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_01

namespace PC2D1.FND05.BoundedRun
open Register StringCodes PC2D1.FND04 PairData
noncomputable section

abbrev State := ℕ × ℕ × ℕ
abbrev Triple := ℕ → ℕ → ℕ → ℕ

def pack (e : ℕ) (c : Config) : State :=
  (match c.tag with | .running => 0 | .halted => 1 | .looping => 2,
   c.pc, code ((List.range (e+1)).map (fun i => c.regs i)))

def execute (n w : ℕ) : State :=
  if n % 2 = 1 then
    let u := n / 2
    let r := fstT u
    (0, sndT u, replace w r (read w r + 1))
  else
    let u := (n - 2) / 2
    let r := fstT u
    if read w r = 0 then (0, sndT (sndT u), w)
    else (0, fstT (sndT u), replace w r (read w r - 1))

def transition (e : ℕ) (q : State) : State :=
  if q.1 = 0 then
    if q.2.1 < length (fstT e) then
      let n := read (fstT e) q.2.1
      if n = 0 then (1, q.2) else execute n q.2.2
    else (2, q.2)
  else q

def sim (e x : ℕ) : ℕ → State
  | 0 => pack e (initial x)
  | s+1 => transition e (sim e x s)

def H (e x s : ℕ) : ℕ := if (sim e x s).1 = 1 then 1 else 0
def V (e x s : ℕ) : ℕ := if (sim e x s).1 = 1 then read (sim e x s).2.2 0 else 0

namespace Spec
def transitionType := ℕ → State → State
def simType := ℕ → ℕ → ℕ → State
def correspondence : Prop := ∀ e x s,
  let c := run (decodeProgram e) (initial x) s
  sim e x s = pack e c ∧ ∀ i, e < i → c.regs i = 0
def permanent : Prop := ∀ p c s t, s ≤ t → (run p c s).tag ≠ .running →
  run p c t = run p c s
def missing : Prop := ∀ (p : Program) (c : Config), c.tag = .running → p.length ≤ c.pc →
  ∀ s, run p c (s+1) = { c with tag := .looping }
def correct : Prop := ∀ e x s,
  let c := run (decodeProgram e) (initial x) s
  H e x s = (if c.tag = .halted then 1 else 0) ∧
  V e x s = (if c.tag = .halted then c.regs 0 else 0)
def stable : Prop := ∀ e x s t, s ≤ t → H e x s = 1 →
  H e x t = 1 ∧ V e x t = V e x s
def primitive : Prop := Primrec₂ transition ∧
  Primrec (fun a : State => sim a.1 a.2.1 a.2.2) ∧
  Primrec (fun a : State => H a.1 a.2.1 a.2.2) ∧
  Primrec (fun a : State => V a.1 a.2.1 a.2.2)
def schemes : Prop :=
  PRScheme.Represents (fun a : Fin 3 → ℕ => H (a 0) (a 1) (a 2)) ∧
  PRScheme.Represents (fun a : Fin 3 → ℕ => V (a 0) (a 1) (a 2))
end Spec
end
end PC2D1.FND05.BoundedRun
