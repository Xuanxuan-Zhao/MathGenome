import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.TwoChoice
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} (r : L.Relations 2)
abbrev F (L : Language.{u,v}) := WithEq L

def mem (x y : Nat) : F L :=
  .atom r (fun i => .var (if i.val = 0 then x else y))
def eq (x y : Nat) : F L := .equal rfl (.var x) (.var y)
def iffF (A B : F L) := (A.imp B).conj (B.imp A)
def pair (i s x y : Nat) : F L :=
  .all i (iffF (mem r i s) ((eq i x).disj (eq i y)))
def sep (i s t : Nat) (Q : F L) : F L :=
  .all i (iffF (mem r i s) ((mem r i t).conj Q))
def eligible (i t x : Nat) : F L :=
  (.ex i (mem r i x) : F L).conj (.all i ((mem r i x).imp (mem r i t)))

/- Offsets from n name zero, one, two, U, V, a, b, the running element,
the graph and the arbitrary starting set, respectively. -/
def choices (n : Nat) : F L :=
  .ex (n+5) (.ex (n+6) ((mem r (n+5) (n+3)).conj
    ((mem r (n+6) (n+4)).conj ((eq (n+3) (n+4)).imp (eq (n+5) (n+6))))))

/-- A function on a pair is specified by its two values and agreement
on coinciding arguments. The inputs need only be inhabited subsets. -/
def localChoice (n : Nat) : F L :=
  .all (n+3) (.all (n+4) ((eligible r (n+7) (n+2) (n+3)).imp
    ((eligible r (n+7) (n+2) (n+4)).imp (choices r n))))

/-- Kuratowski ordered pair membership in f. -/
def entry (n f x a : Nat) : F L :=
  .ex (n+10) (.ex (n+11) (.ex (n+12)
    ((pair r (n+7) (n+10) x x).conj ((pair r (n+7) (n+11) x a).conj
      ((pair r (n+7) (n+12) (n+10) (n+11)).conj (mem r (n+12) f))))))

def value (n x a : Nat) := (mem r a x).conj (entry r n (n+8) x a)

/-- Only the restriction of the graph to eligible inputs and valid
outputs is used. Any total extensional choice graph suffices. -/
def fullChoice (n : Nat) : F L :=
  .ex (n+8) ((.all (n+3) ((eligible r (n+7) (n+2) (n+3)).imp
    (.ex (n+5) (value r n (n+3) (n+5)))) : F L).conj
    (.all (n+3) (.all (n+4) (.all (n+5) (.all (n+6)
      ((value r n (n+3) (n+5)).imp ((value r n (n+4) (n+6)).imp
        ((eq (n+3) (n+4)).imp (eq (n+5) (n+6))))))))))

def principle (n : Nat) (C : F L) : F L :=
  .all n (.all (n+1) (.all (n+2) ((pair r (n+7) (n+2) n (n+1)).imp
    ((Formula.neg (eq n (n+1))).imp C))))

/-- Finite axiom instances with P's parameters left free. -/
def axioms (n : Nat) (P C : F L) : Context L true :=
  [(0, .all (n+9) (.ex n (sep r (n+7) n (n+9) .bot))),
   (1, .all n (.ex (n+1) (pair r (n+7) (n+1) n n))),
   (2, .all n (.all (n+1) (.ex (n+2) (pair r (n+7) (n+2) n (n+1))))),
   (3, .all n (.all (n+2) (.ex (n+3) (sep r (n+7) (n+3) (n+2)
      ((eq (n+7) n).disj P))))),
   (4, .all (n+1) (.all (n+2) (.ex (n+4) (sep r (n+7) (n+4) (n+2)
      ((eq (n+7) (n+1)).disj P))))),
   (5, .all (n+3) (.all (n+4) ((.all (n+7)
      (iffF (mem r (n+7) (n+3)) (mem r (n+7) (n+4))) : F L).imp
        (eq (n+3) (n+4))))),
   (6, principle r n C)]

def Expected : Prop :=
  ∀ {L : Language.{u,v}} (r : L.Relations 2) (P : F L) (n : Nat),
    (∀ x ∈ P.fv, x < n) →
    ∀ C ∈ [localChoice r n, fullChoice r n],
      Nonempty (Deduction false (axioms r n P C) (P.disj P.neg))
end PC2D1.FND04.TwoChoice
