import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HilbertSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C02_01

namespace PC2D1.FND04.Hilbert
open FirstOrder HilbertSyntax
universe u v w
variable {L : Language.{u,v}}

def Models (T : Theory L) (M : Type w) [L.Structure M] [Nonempty M] :=
  ∀ s ∈ T, ∀ ρ : Nat → M, s.val.toFOL.Realize ρ

def push {n : Nat} (g : Nat → Nat ⊕ Fin n) (x : Nat) : Nat → Nat ⊕ Fin (n+1) :=
  Function.update (Sum.map id Fin.castSucc ∘ g) x (.inr (Fin.last n))

/-- The implicational fragment with falsity in the shared named syntax. -/
inductive Basic : FOL.WithEq L → Prop
  | atom {n} (r : L.Relations n) (ts) : Basic (.atom r ts)
  | equal (s t : FOL.Term L) : Basic (.equal rfl s t)
  | bot : Basic .bot
  | imp {a b} : Basic a → Basic b → Basic (.imp a b)
  | all (x) {a} : Basic a → Basic (.all x a)

def encodeAt {n : Nat} (g : Nat → Nat ⊕ Fin n) : FOL.WithEq L → L.BoundedFormula Nat n
  | .atom r ts => .rel r fun i => (ts i).relabel g
  | .equal _ s t => .equal (s.relabel g) (t.relabel g)
  | .bot => .falsum
  | .imp a b => .imp (encodeAt g a) (encodeAt g b)
  | .all x a => .all (encodeAt (push g x) a)
  | .conj a b => ((encodeAt g a).imp (encodeAt g b).not).not
  | .disj a b => (encodeAt g a).not.imp (encodeAt g b)
  | .ex x a => (encodeAt (push g x) a).ex

def encode (a : FOL.WithEq L) : L.Formula Nat := encodeAt Sum.inl a

def translate (T : Theory L) : L.Theory :=
  {s | ∃ a ∈ T, JointFoundations.FND03.asNamed s = encode a.val.toFOL}

namespace Expected
def sound : Prop := ∀ {L : Language.{u,v}} {T : Theory L} {a : Formula L},
  Derives T a → ∀ (M : Type w) [L.Structure M] [Nonempty M], Models T M →
    ∀ ρ : Nat → M, a.toFOL.Realize ρ
def deduction : Prop := ∀ {L : Language.{u,v}} {T : Theory L} (s : Sentence L) {a : Formula L},
  Derives (insert s T) a ↔ Derives T (s.val.imp a)
def complete : Prop := ∀ {L : Language.{u,v}} (T : Theory L) (s : Sentence L),
  Proves T s ↔ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], Models T M →
    ∀ ρ : Nat → M, s.val.toFOL.Realize ρ
def bridge : Prop := ∀ {L : Language.{u,v}} (T : Theory L) (a : FOL.WithEq L) (_ : Basic a),
  Derives T (Formula.expand a) ↔ JointFoundations.FND03.Hilbert.Derives (translate T) (encode a)
def onto : Prop := ∀ {L : Language.{u,v}} (p : L.Formula Nat),
  ∃ a : FOL.WithEq L, Basic a ∧ encode a = p
def closed : Prop := ∀ {L : Language.{u,v}} (s : Sentence L),
  ∃ p : L.Sentence, JointFoundations.FND03.asNamed p = encode s.val.toFOL
def truth : Prop := ∀ {L : Language.{u,v}} (a : FOL.WithEq L)
  {M : Type w} [L.Structure M] [Nonempty M] (ρ : Nat → M),
  (Language.Formula.Realize (encode a) ρ ↔ a.Realize ρ) ∧
  ((Formula.expand a).toFOL.Realize ρ ↔ a.Realize ρ)
def substitution : Prop := ∀ {L : Language.{u,v}} (a : FOL.WithEq L) (σ : Nat → FOL.Term L),
  encode (a.subst σ) = (encode a).subst σ
def alpha : Prop := ∀ {L : Language.{u,v}} (a b : Formula L), a.Alpha b →
  encode a.toFOL = encode b.toFOL
def localBridge : Prop := ∀ {L : Language.{u,v}} (T : Theory L) (a : Formula L),
  Derives T a ↔ JointFoundations.FND03.Hilbert.Derives (translate T) (encode a.toFOL)
end Expected
end PC2D1.FND04.Hilbert
