import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorAdd

namespace PC2D1.FND04.ProgressLift
open Arithmetic HilbertSyntax PABase InductionOrders FiniteRecords CantorCompare

abbrev XT := Tm [1]
abbrev XF := Fm [1]

def extendT : T → XT
  | .var i => .var i
  | .func f ts => .func f fun i => extendT (ts i)

def extend : F → XF
  | .atom r _ => Fin.elim0 r.val
  | .equal s t => .equal (extendT s) (extendT t)
  | .neg a => .neg (extend a)
  | .imp a b => .imp (extend a) (extend b)
  | .all i a => .all i (extend a)

def dom (a : F) := extend (yes a (v 1))
def rel (c : F) := extend (before c (v 1) (v 2))

/-- The graph z = b + [x], with simultaneous substitution for its slots. -/
def jump (s : F) (b x z : Nat) : XF :=
  (extend (at2 s (v 1) (CantorAdd.power (v 2)) (v 3))).subst
    fun | 1 => .var b | 2 => .var x | _ => .var z

def fresh (x : Nat) (Y : XF) := (insert x Y.fv).sup id + 1

def J (p : Presentation) (s : F) (x : Nat) (Y : XF) : XF :=
  let b := fresh x Y
  let z := b+1
  .all b ((p.member (.var b)).imp ((p.below (.var b) x Y).imp
    (.all z ((jump s b x z).imp (p.below (.var z) x Y)))))

def Instances (p : Presentation) (a : Nat) :=
  ∀ x Y, Proves PAX (p.TIbelow a x Y)

def expected : Prop :=
  ∃ (p : Presentation) (a c s n m : F) (A : Nat → Nat → Nat),
    p.arg = 1 ∧ p.left = 1 ∧ p.right = 2 ∧ p.D = dom a ∧ p.R = rel c ∧
    unary a (fun x => (Cantor.valid x).toNat) ∧
    binary c (fun x y => (Cantor.less x y).toNat) ∧
    Primrec₂ A ∧ binary s A ∧ CantorAdd.Laws c a s n m ∧
    (∀ i, i ∈ p.domain ↔ Cantor.Term i) ∧ (∀ i j, p.precedes i j ↔ Cantor.Lt i j) ∧
    (∀ x Y, Proves PAX (close ((p.prog x Y).imp (p.prog x (J p s x Y))))) ∧
    ∀ i, Cantor.Term i → Instances p i → Instances p (Pack.pack i 0)
end PC2D1.FND04.ProgressLift
