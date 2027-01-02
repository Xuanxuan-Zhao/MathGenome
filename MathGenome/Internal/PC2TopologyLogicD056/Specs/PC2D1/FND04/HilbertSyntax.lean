import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FOL

/-! FND04 C03. The trees here precede decoration and numerical coding. -/
namespace PC2D1.FND04.HilbertSyntax
open FirstOrder
universe u v

/-- The logical tags of C03-03. Function letters (including constants)
and predicate letters are supplied by the signature. -/
inductive Formula (L : Language.{u,v}) where
  | atom {n : Nat} (r : L.Relations n) (ts : Fin n → FOL.Term L)
  | equal (s t : FOL.Term L)
  | neg (a : Formula L)
  | imp (a b : Formula L)
  | all (x : Nat) (a : Formula L)

variable {L : Language.{u,v}}

namespace Formula

def toFOL : Formula L → FOL.WithEq L
  | .atom r ts => .atom r ts
  | .equal s t => .equal rfl s t
  | .neg a => a.toFOL.neg
  | .imp a b => .imp a.toFOL b.toFOL
  | .all x a => .all x a.toFOL

def fv (a : Formula L) := a.toFOL.fv

def Alpha (a b : Formula L) := a.toFOL.Alpha b.toFOL

def conj (a b : Formula L) := (a.imp b.neg).neg
def disj (a b : Formula L) := a.neg.imp b
def ex (x : Nat) (a : Formula L) := (all x a.neg).neg
def falsum : Formula L := (all 0 (.equal (.var 0) (.var 0))).neg

/-- Expand the richer C01 notation. In particular its implication
to bottom is the C03 negation tag. -/
def expand : FOL.WithEq L → Formula L
  | .atom r ts => .atom r ts
  | .equal _ s t => .equal s t
  | .bot => falsum
  | .conj a b => conj (expand a) (expand b)
  | .disj a b => disj (expand a) (expand b)
  | .imp a .bot => .neg (expand a)
  | .imp a b => .imp (expand a) (expand b)
  | .all x a => .all x (expand a)
  | .ex x a => ex x (expand a)

/-- As in FOL, shadow the assignment at each binder, renaming only
when its index could capture a free occurrence. -/
def subst : Formula L → (Nat → FOL.Term L) → Formula L
  | .atom r ts, σ => .atom r fun i => (ts i).subst σ
  | .equal s t, σ => .equal (s.subst σ) (t.subst σ)
  | .neg a, σ => .neg (a.subst σ)
  | .imp a b, σ => .imp (a.subst σ) (b.subst σ)
  | .all x a, σ =>
    let y := a.toFOL.binderName x σ
    .all y (a.subst (Function.update σ x (.var y)))

def inst (a : Formula L) (x : Nat) (t : FOL.Term L) := a.subst (FOL.single x t)

end Formula

abbrev Sentence (L : Language.{u,v}) := {a : Formula L // a.fv = ∅}
abbrev Theory (L : Language.{u,v}) := Set (Sentence L)

inductive Pattern (n : Nat) where
  | letter (i : Fin n)
  | neg (a : Pattern n)
  | imp (a b : Pattern n)

variable {n : Nat}

def Pattern.eval (v : Fin n → Bool) : Pattern n → Bool
  | .letter i => v i
  | .neg a => !(a.eval v)
  | .imp a b => !(a.eval v) || b.eval v

def Pattern.fill (f : Fin n → Formula L) : Pattern n → Formula L
  | .letter i => f i
  | .neg a => .neg (a.fill f)
  | .imp a b => .imp (a.fill f) (b.fill f)

/-- Only substitution outputs admit a choice of bound names.
The conclusion index records the actual named formula at each node. -/
inductive HilbertTree (T : Theory L) : Formula L → Type (max u v) where
  | premise (s : Sentence L) (h : s ∈ T) : HilbertTree T s.val
  | taut {k : Nat} (p : Pattern k) (f : Fin k → Formula L)
      (h : ∀ v, p.eval v = true) : HilbertTree T (p.fill f)
  | inst (x : Nat) (a : Formula L) (t : FOL.Term L) (b : Formula L)
      (h : (a.inst x t).Alpha b) : HilbertTree T ((a.all x).imp b)
  | dist (x : Nat) (a b : Formula L) (h : x ∉ a.fv) :
      HilbertTree T (((a.imp b).all x).imp (a.imp (b.all x)))
  | refl (t : FOL.Term L) : HilbertTree T (.equal t t)
  | replace (x : Nat) (a : Formula L) (s t : FOL.Term L) (b c : Formula L)
      (hs : (a.inst x s).Alpha b) (ht : (a.inst x t).Alpha c) :
      HilbertTree T (.imp (.equal s t) (.imp b c))
  | mp {a b : Formula L} (major : HilbertTree T (.imp a b)) (minor : HilbertTree T a) :
      HilbertTree T b
  | gen (x : Nat) {a : Formula L} (d : HilbertTree T a) : HilbertTree T (.all x a)

def Derives (T : Theory L) (a : Formula L) := Nonempty (HilbertTree T a)
def Proves (T : Theory L) (s : Sentence L) := Derives T s.val

namespace Expected
def FormulaType := Language.{u,v} → Type (max u v)
def FormulaValue := @PC2D1.FND04.HilbertSyntax.Formula
def Formula_toFOLType := {L : Language.{u,v}} → Formula L → FOL.WithEq L
def Formula_fvType := {L : Language.{u,v}} → Formula L → Finset Nat
def Formula_AlphaType := {L : Language.{u,v}} → Formula L → Formula L → Prop
def Formula_conjType := {L : Language.{u,v}} → Formula L → Formula L → Formula L
def Formula_disjType := {L : Language.{u,v}} → Formula L → Formula L → Formula L
def Formula_exType := {L : Language.{u,v}} → Nat → Formula L → Formula L
def Formula_falsumType := {L : Language.{u,v}} → Formula L
def Formula_expandType := {L : Language.{u,v}} → FOL.WithEq L → Formula L
def Formula_substType := {L : Language.{u,v}} → Formula L → (Nat → FOL.Term L) → Formula L
def Formula_instType := {L : Language.{u,v}} → Formula L → Nat → FOL.Term L → Formula L
def SentenceType := Language.{u,v} → Type (max u v)
def SentenceValue := @PC2D1.FND04.HilbertSyntax.Sentence
def TheoryType := Language.{u,v} → Type (max u v)
def TheoryValue := @PC2D1.FND04.HilbertSyntax.Theory
def PatternType := Nat → Type
def PatternValue := @PC2D1.FND04.HilbertSyntax.Pattern
def Pattern_evalType := {n : Nat} → (Fin n → Bool) → Pattern n → Bool
def Pattern_fillType := {L : Language.{u,v}} → {n : Nat} → (Fin n → Formula L) → Pattern n → Formula L
def HilbertTreeType := {L : Language.{u,v}} → Theory L → Formula L → Type (max u v)
def HilbertTreeValue := @PC2D1.FND04.HilbertSyntax.HilbertTree
def DerivesType := {L : Language.{u,v}} → Theory L → Formula L → Prop
def ProvesType := {L : Language.{u,v}} → Theory L → Sentence L → Prop
end Expected
end PC2D1.FND04.HilbertSyntax
