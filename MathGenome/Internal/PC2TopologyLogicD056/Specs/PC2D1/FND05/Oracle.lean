import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND05.Oracle
open PC2D1.FND04.PairData
noncomputable section

inductive Instr where
  | ordinary (op : Register.Instr)
  | query (r yes no : ℕ)
  deriving DecidableEq

abbrev Program := List Instr
abbrev Answers := ℕ → Option Bool
abbrev Prefix := SequenceTrees.Word Bool
abbrev Log := List (ℕ × Bool)

structure State where
  cfg : Register.Config
  /-- Most recent question first, including repetitions. -/
  log : Log

def embed (p : Register.Program) : Program := p.map Instr.ordinary

def encodeInstr : Instr → ℕ
  | .ordinary op => 2 * Register.encodeInstr op
  | .query r i j => 2 * pairT r (pairT i j) + 1

def decodeInstr (n : ℕ) : Instr :=
  let u := n / 2
  if n % 2 = 0 then .ordinary (Register.decodeInstr u)
  else .query (fstT u) (fstT (sndT u)) (sndT (sndT u))

def encodeProgram (p : Program) (tag : ℕ) : ℕ :=
  pairT (StringCodes.code (p.map encodeInstr)) tag

def decodeProgram (e : ℕ) : Program :=
  (StringCodes.decode (fstT e)).map decodeInstr

def bit (X : Set ℕ) (n : ℕ) : Bool := by
  classical
  exact decide (n ∈ X)

def characteristic (X : Set ℕ) (n : ℕ) : ℕ := (bit X n).toNat

def full (X : Set ℕ) : Answers := fun n => some (bit X n)

def finite (σ : Prefix) : Answers := fun n => σ[n]?

def initial (x : ℕ) : State := ⟨Register.initial x, []⟩

/-- Query entries are handled separately before calling the ordinary transition. -/
def eraseQueries (p : Program) : Register.Program :=
  p.map fun
    | .ordinary op => op
    | .query _ _ _ => .halt

def step (p : Program) (a : Answers) (z : State) : State :=
  let c := z.cfg
  match c.tag with
  | .halted | .looping => z
  | .running =>
    match p[c.pc]? with
    | some (.query r i j) =>
      let n := c.regs r
      match a n with
      | none => ⟨{ c with tag := .looping }, z.log⟩
      | some b => ⟨Register.start (if b then i else j) c.regs, (n,b) :: z.log⟩
    | _ => ⟨Register.step (eraseQueries p) c, z.log⟩

def run (p : Program) (a : Answers) (z : State) : ℕ → State
  | 0 => z
  | s + 1 => step p a (run p a z s)

def stage (e : ℕ) (a : Answers) (x s : ℕ) : State :=
  run (decodeProgram e) a (initial x) s

def use : Log → ℕ
  | [] => 0
  | (n, _) :: qs => max (n + 1) (use qs)

/-- The time bound and log determine the entire run by replay from e,x. -/
def transcriptCode (s : ℕ) (qs : Log) : ℕ :=
  pairT s (StringCodes.code (qs.map fun q => 2 * q.1 + q.2.toNat))

def decodeTranscript (t : ℕ) : ℕ × Log :=
  (fstT t, (StringCodes.decode (sndT t)).map fun u => (u / 2, u % 2 == 1))

def agrees (a : Answers) (qs : Log) : Prop :=
  ∀ q ∈ qs, a q.1 = some q.2

def haltsAt (e : ℕ) (a : Answers) (x s : ℕ) : Prop :=
  (stage e a x s).cfg.tag = .halted

def bounded (e : ℕ) (a : Answers) (x s : ℕ) : Option ℕ :=
  if (stage e a x s).cfg.tag = .halted then some ((stage e a x s).cfg.regs 0)
  else none

def finish (e : ℕ) (a : Answers) (x : ℕ) : Part State :=
  ⟨∃ s, haltsAt e a x s, fun h => stage e a x (by classical exact Nat.find h)⟩

def eval (e : ℕ) (a : Answers) (x : ℕ) : Part ℕ :=
  Part.map (fun z => z.cfg.regs 0) (finish e a x)

def runUse (e : ℕ) (a : Answers) (x : ℕ) : Part ℕ :=
  Part.map (fun z => use z.log) (finish e a x)

def phi (e : ℕ) (X : Set ℕ) : ℕ → Part ℕ := eval e (full X)

def phiPrefix (e : ℕ) (σ : Prefix) : ℕ → Part ℕ := eval e (finite σ)

def phiStage (e : ℕ) (X : Set ℕ) : ℕ → ℕ → Option ℕ := bounded e (full X)

def phiPrefixStage (e : ℕ) (σ : Prefix) : ℕ → ℕ → Option ℕ := bounded e (finite σ)

def computes (e : ℕ) (X : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, f x ∈ phi e X x

def functionReducible (f : ℕ → ℕ) (X : Set ℕ) : Prop := ∃ e, computes e X f

def turingLE (A X : Set ℕ) : Prop := functionReducible (characteristic A) X

def turingEquiv (A B : Set ℕ) : Prop := turingLE A B ∧ turingLE B A

def enumerates (e : ℕ) (X A : Set ℕ) : Prop :=
  ∃ f : SequenceTrees.Stream ℕ, computes e X f ∧ ∀ x, x ∈ A ↔ ∃ s, f s = x + 1

def enumerable (A X : Set ℕ) : Prop := ∃ e, enumerates e X A

def join (X Y : Set ℕ) : Set ℕ :=
  (fun n => 2 * n) '' X ∪ (fun n => 2 * n + 1) '' Y

def jump (X : Set ℕ) : Set ℕ := {e | (phi e X e).Dom}

def iterJump (X : Set ℕ) : ℕ → Set ℕ
  | 0 => X
  | n + 1 => jump (iterJump X n)

def K : Set ℕ := jump ∅

namespace Types
def ProgramType := Type
def AnswersType := Type
def PrefixType := Type
def LogType := Type
def embedType := Register.Program → Program
def encodeInstrType := Instr → ℕ
def decodeInstrType := ℕ → Instr
def encodeProgramType := Program → ℕ → ℕ
def decodeProgramType := ℕ → Program
def bitType := Set ℕ → ℕ → Bool
def characteristicType := Set ℕ → ℕ → ℕ
def fullType := Set ℕ → Answers
def finiteType := Prefix → Answers
def initialType := ℕ → State
def eraseQueriesType := Program → Register.Program
def stepType := Program → Answers → State → State
def runType := Program → Answers → State → ℕ → State
def stageType := ℕ → Answers → ℕ → ℕ → State
def useType := Log → ℕ
def transcriptCodeType := ℕ → Log → ℕ
def decodeTranscriptType := ℕ → ℕ × Log
def agreesType := Answers → Log → Prop
def haltsAtType := ℕ → Answers → ℕ → ℕ → Prop
def boundedType := ℕ → Answers → ℕ → ℕ → Option ℕ
def finishType := ℕ → Answers → ℕ → Part State
def evalType := ℕ → Answers → ℕ → Part ℕ
def runUseType := ℕ → Answers → ℕ → Part ℕ
def phiType := ℕ → Set ℕ → ℕ → Part ℕ
def phiPrefixType := ℕ → Prefix → ℕ → Part ℕ
def phiStageType := ℕ → Set ℕ → ℕ → ℕ → Option ℕ
def phiPrefixStageType := ℕ → Prefix → ℕ → ℕ → Option ℕ
def computesType := ℕ → Set ℕ → (ℕ → ℕ) → Prop
def functionReducibleType := (ℕ → ℕ) → Set ℕ → Prop
def turingLEType := Set ℕ → Set ℕ → Prop
def turingEquivType := Set ℕ → Set ℕ → Prop
def enumeratesType := ℕ → Set ℕ → Set ℕ → Prop
def enumerableType := Set ℕ → Set ℕ → Prop
def joinType := Set ℕ → Set ℕ → Set ℕ
def jumpType := Set ℕ → Set ℕ
def iterJumpType := Set ℕ → ℕ → Set ℕ
def KType := Set ℕ
end Types
end
end PC2D1.FND05.Oracle
