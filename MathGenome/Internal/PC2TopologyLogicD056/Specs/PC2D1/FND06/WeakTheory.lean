import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetProof
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules

namespace PC2D1.FND06.WeakTheory
open JointFoundations.FND02
open GameRules (Player)
open FirstOrder.Language

def base : L.Theory := SetTheory.weakTheory
def provable : L.Sentence → Prop := SetProof.proves base

variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up₁" x:max => some x
local notation "up₂" x:max => some (some x)
local notation "up₃" x:max => some (some (some x))
local notation "up₄" x:max => some (some (some (some x)))

def omega (w : α) : Form α := Core.Choice.leastInductive w

/-- A graph with domain d and values among the moves in M. -/
def sequence (M d f : α) : Form α :=
  Core.functionGraph f d ⊓ Core.ball d (Core.bex (up₁ M) (Core.eval (up₂ f) v1 v0))

/-- On nodes, inclusion of graphs is initial segment. -/
def step (s t : α) : Form α :=
  Core.subset s t ⊓ Core.exist (Core.domain (up₁ s) v0 ⊓
    Core.exist (Core.domain (up₂ t) v0 ⊓ Core.successor v1 v0))

def tree (w M T : α) : Form α :=
  Core.ball T (Core.bex (up₁ w) (sequence (up₂ M) v0 v1 ⊓
    Core.ball v0 (Core.bex (up₃ T) (Core.restriction v3 v1 v0))))

def pruned (w M T : α) : Form α :=
  tree w M T ⊓ Core.bex T (Core.empty v0) ⊓
    Core.ball T (Core.bex (up₁ T) (step v1 v0))

def play (w M T x : α) : Form α :=
  sequence M w x ⊓ Core.ball w (Core.bex (up₁ T) (Core.restriction (up₂ x) v1 v0))

/-- The even levels form an alternating subset of the internal omega. -/
def evenLevels (w e : α) : Form α :=
  Core.subset e w ⊓ Core.bex e (Core.empty v0) ⊓
    Core.ball w (Core.ball (up₁ w) ((Core.successor v1 v0).imp
      ((Core.mem v0 (up₂ e)).iff (Core.mem v1 (up₂ e)).not)))

def turn (P : Player) (w s : α) : Form α :=
  let first := Core.exist (evenLevels (up₁ w) v0 ⊓ Core.bex v0 (Core.domain (up₂ s) v0))
  match P with
  | .I => first
  | .II => first.not

/-- T is the ambient game tree. Every opponent extension must be retained. -/
def quasi (P : Player) (w M T S : α) : Form α :=
  pruned w M S ⊓ Core.subset S T ⊓
    Core.ball S ((turn P (up₁ w) v0).not.imp
      (Core.ball (up₁ T) ((step v1 v0).imp (Core.mem v0 (up₂ S)))))

/-- Pruning gives existence. A child graph uniquely specifies the new move. -/
def strategy (P : Player) (w M T S : α) : Form α :=
  quasi P w M T S ⊓ Core.ball S ((turn P (up₁ w) v0).imp
    (Core.ball (up₁ S) (Core.ball (up₂ S)
      ((step v2 v1 ⊓ step v2 v0).imp (Core.eq v1 v0)))))

/-- A is I's test on a single play in the distinguished slot. -/
def winning (P : Player) (w M T S : α) (A : Form (Option α)) : Form α :=
  strategy P w M T S ⊓ Core.univ ((play (up₁ w) (up₁ M) (up₁ S) v0).imp
    (match P with | .I => A | .II => A.not))

def hasWin (P : Player) (w M T : α) (A : Form (Option α)) : Form α :=
  Core.exist (winning P (up₁ w) (up₁ M) (up₁ T) v0
    (Formula.relabel (Option.map some) A))

def determined (w M T : α) (A : Form (Option α)) : Form α :=
  hasWin .I w M T A ⊔ hasWin .II w M T A

/-- C is a graph of rows, each a graph of sets of nodes. -/
def row (w T r : α) : Form α :=
  Core.functionGraph r w ⊓ Core.ball w (Core.exist
    (Core.eval (up₂ r) v1 v0 ⊓ Core.subset v0 (up₂ T)))

def table (w T C : α) : Form α :=
  Core.functionGraph C w ⊓ Core.ball w (Core.exist
    (Core.eval (up₂ C) v1 v0 ⊓ row (up₂ w) (up₂ T) v0))

def game (w M T C : α) : Form α :=
  omega w ⊓ pruned w M T ⊓ table w T C

def hit (U x : α) : Form α := Core.bex U (Core.subset v0 (up₁ x))

def payoff (w C x : α) : Form α :=
  Core.bex w (Core.exist (Core.eval (up₂ C) v1 v0 ⊓
    Core.ball (up₂ w) (Core.exist (Core.eval v2 v1 v0 ⊓ hit v0 (up₄ x)))))

def codedDetermined (w M T C : α) : Form α :=
  determined w M T (payoff (up₁ w) (up₁ C) v0)

/-- The statement for C06-04a, with no assertion here of its derivability. -/
def codedSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ
    ((game v3 v2 v1 v0).imp (codedDetermined v3 v2 v1 v0)))))

namespace Expected
def theory := L.Theory
def proofType := L.Sentence → Prop
def sentence := L.Sentence
def unary := ∀ {α : Type}, α → Form α
def binary := ∀ {α : Type}, α → α → Form α
def ternary := ∀ {α : Type}, α → α → α → Form α
def four := ∀ {α : Type}, α → α → α → α → Form α
def side := ∀ {α : Type}, Player → α → α → Form α
def strat := ∀ {α : Type}, Player → α → α → α → α → Form α
def win := ∀ {α : Type}, Player → α → α → α → α → Form (Option α) → Form α
def canWin := ∀ {α : Type}, Player → α → α → α → Form (Option α) → Form α
def det := ∀ {α : Type}, α → α → α → Form (Option α) → Form α
end Expected
end PC2D1.FND06.WeakTheory
