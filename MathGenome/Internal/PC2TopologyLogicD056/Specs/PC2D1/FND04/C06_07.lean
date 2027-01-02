import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PredicateSub
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_06

namespace PC2D1.FND04.C06_07
open Arithmetic Negative InductionOrders
abbrev F := HA.Form [1]
abbrev expand := @HilbertSyntax.Formula.expand (lang [1])

theorem expandFree (A : F) : (expand A).fv = A.fv := by
  unfold expand HilbertSyntax.Formula.fv
  induction A with
  | imp a b i j =>
    cases b <;> simp_all [HilbertSyntax.Formula.expand, HilbertSyntax.Formula.toFOL,
      FOL.Formula.neg, FOL.Formula.fv]
  | _ => simp [HilbertSyntax.Formula.expand, HilbertSyntax.Formula.toFOL,
      HilbertSyntax.Formula.falsum, HilbertSyntax.Formula.ex, HilbertSyntax.Formula.disj,
      HilbertSyntax.Formula.conj, FOL.Formula.neg, FOL.Formula.fv, *]

/-- Retain the primitive connectives of C06 even when their classical
expansions coincide. Purity excludes every occurrence of the new letter. -/
structure Data where
  D : F
  R : F
  arg : Nat
  left : Nat
  right : Nat
  distinct : left ≠ right
  pureD : IsArithmetic (expand D)
  pureR : IsArithmetic (expand R)
  freeD : D.fv ⊆ {arg}
  freeR : R.fv ⊆ {left, right}

def Data.order (p : Data) : Presentation :=
  ⟨expand p.D, expand p.R, p.arg, p.left, p.right, p.distinct, p.pureD, p.pureR,
   by rw [expandFree]; exact p.freeD, by rw [expandFree]; exact p.freeR⟩

def body (p : Data) (x : Nat) (A : F) : F :=
  let y := (insert x A.fv).sup id + 1
  let D := p.D.inst p.arg (.var x)
  let E := p.D.inst p.arg (.var y)
  let R := p.R.subst (Function.update (FOL.single p.left (.var y)) p.right (.var x))
  PredicateSub.inductionForm true [] x y D E R A (A.inst x (.var y))

def TI (p : Data) (x : Nat) (A : F) := HA.universalClosure (body p x A)
def test (p : Data) := HA.PAX ∅ (TI p 0 (HA.X (.var 0)))
def scheme (p : Data) := ∀ x A, HA.PAX ∅ (TI p x A)
def restricted (p : Data) := ∀ x A, HA.NegativeX A → HA.HAX ∅ (TI p x A)

/-- The inclusion of pure arithmetic into the one-letter extension. -/
def liftTerm : Tm [] → Tm [1]
  | .var x => .var x
  | .func f ts => .func f fun i => liftTerm (ts i)

def liftForm : HA.Form [] → F
  | .atom r _ => Fin.elim0 r.val
  | .equal h s t => .equal h (liftTerm s) (liftTerm t)
  | .bot => .bot
  | .conj a b => .conj (liftForm a) (liftForm b)
  | .disj a b => .disj (liftForm a) (liftForm b)
  | .imp a b => .imp (liftForm a) (liftForm b)
  | .all x a => .all x (liftForm a)
  | .ex x a => .ex x (liftForm a)

def agreement (A : F) := ∃ a : HA.Form [], liftForm a = A ∧
  HA.HA ∅ (a.imp (translate a)) ∧ HA.HA ∅ ((translate a).imp a)

def types (Q : Data → Prop) : Set Ordinal.{0} :=
  Set.range fun p : {p : Data // p.order.Ordered ∧ Q p} => p.val.order.otp p.property.1

namespace Expected
def instances := ∀ p, test p → scheme p
def forward := ∀ p : Data, agreement p.D → agreement p.R → scheme p → restricted p
def backward := ∀ p, restricted p → test p
def ordinals := types test = types restricted
def suprema := IsLUB (types test) (sSup (types test)) ∧
  IsLUB (types restricted) (sSup (types restricted)) ∧ sSup (types test) = sSup (types restricted)
end Expected
end PC2D1.FND04.C06_07
