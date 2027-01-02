import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes

namespace PC2D1.FND05.ArithmeticForcing
open PC2D1.FND04.Arithmetic StringCodes Hierarchy Function
abbrev Env := ℕ → ℕ

inductive Form where
  | eq (s t : Tm [1])
  | pred (t : Tm [1])
  | neg (a : Form)
  | disj (a b : Form)
  | ex (i : ℕ) (a : Form)

def value (t : Tm [1]) (r : Env) : ℕ :=
  letI := expansion ∅
  t.realize r

def holds : Form → Set ℕ → Env → Prop
  | .eq s t, _, r => value s r = value t r
  | .pred t, G, r => value t r ∈ G
  | .neg a, G, r => ¬ holds a G r
  | .disj a b, G, r => holds a G r ∨ holds b G r
  | .ex i a, G, r => ∃ n, holds a G (update r i n)

/-- Total decoding of binary strings. Entry 1 denotes true, all other entries false. -/
def Extends (p q : ℕ) : Prop :=
  length p ≤ length q ∧ ∀ i < length p, (read p i = 1 ↔ read q i = 1)

def Stem (G : Set ℕ) (p : ℕ) : Prop :=
  ∀ i < length p, (read p i = 1 ↔ i ∈ G)

def force : Form → ℕ → Env → Prop
  | .eq s t, _, r => value s r = value t r
  | .pred t, p, r => value t r < length p ∧ read p (value t r) = 1
  | .neg a, p, r => ∀ q, Extends p q → ¬ force a q r
  | .disj a b, p, r => force a p r ∨ force b p r
  | .ex i a, p, r => ∃ n, force a p (update r i n)

def subs : Form → List Form
  | .neg a => .neg a :: subs a
  | .disj a b => .disj a b :: (subs a ++ subs b)
  | .ex i a => .ex i a :: subs a
  | a => [a]

def Decides (a : Form) (p : ℕ) (r : Env) := force a p r ∨ force (.neg a) p r

def GenericFor (a : Form) (G : Set ℕ) :=
  ∀ b ∈ subs a, ∀ r, ∃ p, Stem G p ∧ Decides b p r

def indexed (l : List Form) (i p u : ℕ) :=
  ∃ a, l[i]? = some a ∧ force a p (read u)

namespace Expected

def generality : Prop :=
  ∀ f : Fm [1], ∃ a : Form, ∀ G r, holds a G r ↔
    (letI := expansion G
     f.toFOL.Realize r)

def persistence : Prop :=
  ∀ a p q r, Extends p q → force a p r → force a q r

def density : Prop :=
  ∀ a p r, ∃ q, Extends p q ∧ Decides a q r

def truth : Prop :=
  ∀ a G, GenericFor a G → ∀ b ∈ subs a, ∀ r,
    holds b G r ↔ ∃ p, Stem G p ∧ force b p r

def assignments : Prop :=
  ∀ a r, ∃ u, ∀ p, force a p r ↔ force a p (read u)

def definability : Prop :=
  ∀ l : List Form, ∃ f : Fm [1], defines ∅ f
    {x : Fin 3 → ℕ | indexed l (x 0) (x 1) (x 2)}

def forceType := Form → ℕ → Env → Prop
def indexedType := List Form → ℕ → ℕ → ℕ → Prop
def genericType := Form → Set ℕ → Prop
end Expected
end PC2D1.FND05.ArithmeticForcing
