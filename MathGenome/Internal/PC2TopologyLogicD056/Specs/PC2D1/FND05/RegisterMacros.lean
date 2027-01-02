import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_01

namespace PC2D1.FND05.Register.Macros
open PC2D1.FND04.PairData
noncomputable section

def shift (d : ℕ) : Instr → Instr
  | .halt => .halt
  | .inc r i => .inc r (d+i)
  | .dec r i j => .dec r (d+i) (d+j)

def relocate (d : ℕ) (p : Program) := p.map (shift d)
def seq (p q : Program) := p ++ relocate p.length q

def touches (r : ℕ) : Instr → Prop
  | .halt => False
  | .inc a _ | .dec a _ _ => r = a

def unused (p : Program) (r : ℕ) := ∀ i ∈ p, ¬ touches r i

structure Block where
  body : Program
  exit : ℕ
  live : List ℕ
  scratch : List ℕ
  separate : List.Disjoint live scratch
  footprint : ∀ r, r ∉ live → r ∉ scratch → unused body r

/-- Finite running segments. No fetch is required at the endpoint. -/
inductive Trace (p : Program) : ℕ → Registers → ℕ → Registers → ℕ → Prop where
  | done (i s) : Trace p i s i s 0
  | next {i s j t k u n} (h : step p (start i s) = start j t)
      (tail : Trace p j t k u n) : Trace p i s k u (n+1)

def Reaches (p : Program) (i : ℕ) (s : Registers) (j : ℕ) (t : Registers) :=
  ∃ n, Trace p i s j t n

def Executes (p : Program) (s t : Registers) := Reaches p 0 s p.length t

def Block.returns (b : Block) (s t : Registers) :=
  Reaches b.body 0 s b.exit t ∧ ∀ r ∈ b.scratch, t r = 0

def jump (z j : ℕ) : Program := [.dec z j j]
def clear (a : ℕ) : Program := [.dec a 0 1]
def move (a b : ℕ) : Program := [.dec a 1 2, .inc b 0]
def splitMove (a b c : ℕ) : Program := [.dec a 1 3, .inc b 2, .inc c 0]
def copy (a b c : ℕ) :=
  seq (clear b) (seq (clear c) (seq (splitMove a b c) (move c a)))
def load (a n : ℕ) : Program := (List.range n).map fun i => .inc a (i+1)

def raw (p : Program) := StringCodes.code (p.map encodeInstr)
def shiftCode (d u : ℕ) :=
  StringCodes.code ((StringCodes.decode u).map fun i => encodeInstr (shift d (decodeInstr i)))
def seqCode (u v : ℕ) := StringCodes.concat u (shiftCode (StringCodes.length u) v)

namespace Spec
def sound : Prop := ∀ {p i s j t n}, Trace p i s j t n →
  run p (start i s) n = start j t
def embedding : Prop := ∀ {p i s j t n}, Trace p i s j t n →
  ∀ (l r : Program), Trace (l ++ relocate l.length p ++ r)
    (l.length+i) s (l.length+j) t n
def composition : Prop := ∀ {p q s t u}, Executes p s t → Executes q t u → Executes (seq p q) s u
def extension : Prop := ∀ {p i s j t n}, Trace p i s j t n → ∀ a, unused p a →
  t a = s a ∧ ∀ v, Trace p i (s.update a v) j (t.update a v) n
def frame : Prop := ∀ {b : Block} {s t}, b.returns s t →
  ∀ r, r ∉ b.live → r ∉ b.scratch → t r = s r
def fresh : Prop := ∀ p : Program, ∀ r > raw p, unused p r
def jumping : Prop := ∀ (s : Registers) z j, s z = 0 → Reaches (jump z j) 0 s j s
def clearing : Prop := ∀ (s : Registers) a, Executes (clear a) s (s.update a 0)
def moving : Prop := ∀ (s : Registers) a b, a ≠ b →
  Executes (move a b) s ((s.update a 0).update b (s b + s a))
def copying : Prop := ∀ (s : Registers) a b c, a ≠ b → a ≠ c → b ≠ c →
  Executes (copy a b c) s ((s.update b (s a)).update c 0)
def loading : Prop := ∀ (s : Registers) a n, Executes (load a n) s (s.update a (s a + n))
def coding : Prop := (∀ d p, shiftCode d (raw p) = raw (relocate d p)) ∧
  (∀ p q, StringCodes.concat (raw p) (raw q) = raw (p ++ q)) ∧
  (∀ p q, seqCode (raw p) (raw q) = raw (seq p q)) ∧
  Primrec₂ shiftCode ∧ Primrec₂ StringCodes.concat ∧ Primrec₂ seqCode ∧
  Primrec₂ (fun a n => raw (load a n)) ∧
  Primrec₂ (fun z j => raw (jump z j)) ∧ Primrec (fun a => raw (clear a)) ∧
  Primrec₂ (fun a b => raw (move a b)) ∧
  Primrec₂ (fun a (bc : ℕ × ℕ) => raw (copy a bc.1 bc.2))
def shiftType := ℕ → Instr → Instr
def relocateType := ℕ → Program → Program
def seqType := Program → Program → Program
def unusedType := Program → ℕ → Prop
def ReachesType := Program → ℕ → Registers → ℕ → Registers → Prop
def ExecutesType := Program → Registers → Registers → Prop
def jumpType := ℕ → ℕ → Program
def clearType := ℕ → Program
def moveType := ℕ → ℕ → Program
def copyType := ℕ → ℕ → ℕ → Program
def loadType := ℕ → ℕ → Program
def rawType := Program → ℕ
def shiftCodeType := ℕ → ℕ → ℕ
def seqCodeType := ℕ → ℕ → ℕ
end Spec
end
end PC2D1.FND05.Register.Macros
