import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Pack

namespace PC2D1.FND04.Machine

/-- Only registers named by the finite instruction list can be accessed. -/
abbrev Reg := ℕ → ℕ
abbrev State := ℕ × Reg

inductive Instr where
  | inc (r next : ℕ)
  | dec (r zero pos : ℕ)
  | out (r next : ℕ)
  | halt (r : ℕ)
  | jump (next : ℕ)

abbrev Program := List Instr

def fetch (P : Program) (q : ℕ) := P.getD q (.halt 0)

def advance (i : Instr) (s : State) : State :=
  match i with
  | .inc r q => (q, Function.update s.2 r (s.2 r + 1))
  | .dec r z q => if s.2 r = 0 then (z,s.2) else (q, Function.update s.2 r (s.2 r - 1))
  | .out _ q | .jump q => (q,s.2)
  | .halt _ => s

/-- The bit distinguishes terminal results from continuing emissions. -/
def signal (i : Instr) (v : Reg) : Option (Bool × ℕ) :=
  match i with
  | .out r _ => some (false,v r)
  | .halt r => some (true,v r)
  | _ => none

def step (P : Program) (s : State) := advance (fetch P s.1) s
def observe (P : Program) (s : State) := signal (fetch P s.1) s.2

def init {n : ℕ} (x : Fin n → ℕ) : State :=
  (0, fun i => if h : i < n then x ⟨i,h⟩ else 0)

def event {n : ℕ} (P : Program) (x : Fin n → ℕ) (t : ℕ) :=
  observe P ((step P)^[t] (init x))

def Seen {n : ℕ} (P : Program) (x : Fin n → ℕ) (b : Bool) (y : ℕ) :=
  ∃ t, event P x t = some (b,y)

def single (x : ℕ) : Fin 1 → ℕ := fun _ => x

def First (R : ℕ → ℕ → Prop) (x w : ℕ) := R x w ∧ ∀ i < w, ¬R x i

def Valid (R : ℕ → ℕ → Prop) (k : ℕ) :=
  Pack.pack (Pack.left k) (Pack.right k) = k ∧ R (Pack.left k) (Pack.right k)

namespace Spec

def stages : Prop := ∀ (P : Program) (n : ℕ),
  Primrec₂ (@event n P) ∧
  PrimrecPred (fun a : (Fin n → ℕ) × ℕ × Bool × ℕ => event P a.1 a.2.1 = some a.2.2) ∧
  PrimrecPred (fun a : (Fin n → ℕ) × ℕ × Bool × ℕ =>
    ∃ t ≤ a.2.1, event P a.1 t = some a.2.2)

def absorbing : Prop := ∀ P s y, observe P s = some (true,y) → step P s = s

def computes : Prop := ∀ {n : ℕ} (f : (Fin n → ℕ) → ℕ), Primrec f →
  ∃ P : Program, ∀ x b y, Seen P x b y ↔ b = true ∧ y = f x

def decides : Prop := ∀ {n : ℕ} (p : (Fin n → ℕ) → Prop) [DecidablePred p], PrimrecPred p →
  ∃ P : Program, ∀ x b y, Seen P x b y ↔ b = true ∧ y = if p x then 1 else 0

def search : Prop := ∀ R : ℕ → ℕ → Prop, PrimrecRel R →
  ∃ P : Program, ∀ x, (∀ b y, Seen P (single x) b y ↔ b = true ∧ First R x y) ∧
    ((∃ y, Seen P (single x) true y) ↔ ∃ w, R x w)

def enumerate : Prop := ∀ R : ℕ → ℕ → Prop, PrimrecRel R →
  ∃ P : Program, ∀ b k, Seen P (n := 0) (fun _ => 0) b k ↔ b = false ∧ Valid R k

def enumerateInputs : Prop := ∀ R : ℕ → ℕ → Prop, PrimrecRel R →
  ∃ P : Program, ∀ b x, Seen P (n := 0) (fun _ => 0) b x ↔ b = false ∧ ∃ w, R x w

end Spec
end PC2D1.FND04.Machine
