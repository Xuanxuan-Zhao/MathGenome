import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Binding

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding

/-- Forget the generic node encoding after readback. The fallback is for
malformed arities outside the lambda fragment. Grafting and readback
preserve the number of children at every retained node. -/
def decode : Raw Unit LamLabel → Lam
  | .var x => .var x.2
  | .node _ .app (n := n+2) _ _ c =>
      .app (decode (c ⟨0, by omega⟩)) (decode (c ⟨1, by omega⟩))
  | .node _ .abs (b := b+1) (n := n+1) names _ c =>
      .abs (names ⟨0, by omega⟩).2 (decode (c ⟨0, by omega⟩))
  | _ => .var 0

/-- M[N/x], using the shared free-leaf graft and fresh readback. -/
def subst (m : Lam) (x : Nat) (a : Lam) : Lam :=
  decode (m.raw.subst (Assignment.single ((), x) a.raw (Subsingleton.elim _ _)))

/-- One contraction on alpha classes, presented on representatives.
Changing representatives alone does not count as a contraction. -/
inductive Step : Lam → Lam → Prop where
  | root (x : Nat) (m a : Lam) : Step (.app (.abs x m) a) (subst m x a)
  | left {m m' a} : Step m m' → Step (.app m a) (.app m' a)
  | right {m a a'} : Step a a' → Step (.app m a) (.app m a')
  | abs {x m m'} : Step m m' → Step (.abs x m) (.abs x m')
  | alpha {m p q n} : Lam.Alpha m p → Step p q → Lam.Alpha q n → Step m n

/-- Finite chains with equality of alpha classes as the empty chain. -/
inductive Star (r : Lam → Lam → Prop) : Lam → Lam → Prop where
  | refl {m n} : Lam.Alpha m n → Star r m n
  | tail {m p n} : Star r m p → r p n → Star r m n

def Many := Star Step

def Zigzag := Star (fun m n => Step m n ∨ Step n m)

/-- The application rule remains available even at a redex. -/
inductive Parallel : Lam → Lam → Prop where
  | var (x : Nat) : Parallel (.var x) (.var x)
  | abs {x m m'} : Parallel m m' → Parallel (.abs x m) (.abs x m')
  | app {m m' a a'} : Parallel m m' → Parallel a a' →
      Parallel (.app m a) (.app m' a')
  | root {x m m' a a'} : Parallel m m' → Parallel a a' →
      Parallel (.app (.abs x m) a) (subst m' x a')
  | alpha {m p q n} : Lam.Alpha m p → Parallel p q → Lam.Alpha q n → Parallel m n

def ParallelMany := Star Parallel

/-- Only redexes present before developing the children contract. -/
def develop : Lam → Lam
  | .var x => .var x
  | .abs x m => .abs x (develop m)
  | .app (.abs x m) a => subst (develop m) x (develop a)
  | .app f a => .app (develop f) (develop a)

namespace Expected
def substType := Lam → Nat → Lam → Lam
def substValue := subst
def StepType := Lam → Lam → Prop
def StepValue := Step
def StarType := (Lam → Lam → Prop) → Lam → Lam → Prop
def StarValue := Star
def ManyType := Lam → Lam → Prop
def ManyValue := Many
def ZigzagType := Lam → Lam → Prop
def ZigzagValue := Zigzag
def ParallelType := Lam → Lam → Prop
def ParallelValue := Parallel
def ParallelManyType := Lam → Lam → Prop
def ParallelManyValue := ParallelMany
def developType := Lam → Lam
def developValue := develop
end Expected
end PC2D1.FND04.Beta
