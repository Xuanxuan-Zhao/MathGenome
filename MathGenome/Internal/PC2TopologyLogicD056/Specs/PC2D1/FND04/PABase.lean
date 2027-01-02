import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hilbert

namespace PC2D1.FND04.PABase
open Arithmetic HilbertSyntax
abbrev T := Tm []
abbrev F := Fm []
def v (i : Nat) : T := .var i

section
local infixl:65 " ⊕ₐ " => Arithmetic.add
local infixl:70 " ⊗ₐ " => Arithmetic.mul
local infix:50 " ≐ " => Formula.equal
local infix:50 " ≼ " => Arithmetic.le
local infix:50 " ≺ " => Arithmetic.lt
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infixr:32 " ⋎ " => Formula.disj

def laws : List F :=
  let x := v 0
  let y := v 1
  let z := v 2
  let one : T := succ zero
  [zero ⊕ₐ y ≐ y, succ x ⊕ₐ y ≐ succ (x ⊕ₐ y),
   x ⊕ₐ y ⊕ₐ z ≐ x ⊕ₐ (y ⊕ₐ z), x ⊕ₐ y ≐ y ⊕ₐ x,
   x ⊕ₐ z ≐ y ⊕ₐ z ⟹ x ≐ y, z ⊕ₐ x ≐ z ⊕ₐ y ⟹ x ≐ y,
   zero ⊗ₐ y ≐ zero, succ x ⊗ₐ y ≐ x ⊗ₐ y ⊕ₐ y,
   x ⊗ₐ (y ⊕ₐ z) ≐ x ⊗ₐ y ⊕ₐ x ⊗ₐ z,
   (x ⊕ₐ y) ⊗ₐ z ≐ x ⊗ₐ z ⊕ₐ y ⊗ₐ z,
   x ⊗ₐ y ≐ y ⊗ₐ x, x ⊗ₐ y ⊗ₐ z ≐ x ⊗ₐ (y ⊗ₐ z),
   one ⊗ₐ y ≐ y, x ⊗ₐ one ≐ x, (one ≐ zero).neg,
   x ≼ x, x ≼ y ⟹ y ≼ z ⟹ x ≼ z, x ≼ y ⟹ y ≼ x ⟹ x ≐ y,
   zero ≼ x, x ≼ y ⋎ y ≼ x, x ≺ y ⋎ x ≐ y ⋎ y ≺ x,
   x ≺ y ⟹ (y ≼ x).neg, (y ≼ x).neg ⟹ x ≺ y,
   x ≺ succ x, x ≺ succ y ⟹ x ≼ y, x ≼ y ⟹ x ≺ succ y,
   x ≼ y ⟹ x ⊕ₐ z ≼ y ⊕ₐ z, x ⊕ₐ z ≼ y ⊕ₐ z ⟹ x ≼ y,
   x ≺ y ⟹ x ⊕ₐ z ≺ y ⊕ₐ z, x ⊕ₐ z ≺ y ⊕ₐ z ⟹ x ≺ y,
   x ≼ y ⟹ x ⊗ₐ z ≼ y ⊗ₐ z, zero ≺ z ⟹ x ≺ y ⟹ x ⊗ₐ z ≺ y ⊗ₐ z,
   zero ≺ y ⟹ x ≺ x ⊕ₐ y]

def leastBody (x : Nat) (a : F) : F :=
  let y := max x (a.fv.sup id) + 1
  (Formula.ex x a) ⟹ Formula.ex x (a ⋏ boundedAll true y (v x) (a.inst x (v y)).neg)

def dividesWith (u m q r : T) : F :=
  u ≐ q ⊗ₐ m ⊕ₐ r ⋏ r ≺ m

def existsDiv (u m : T) : F :=
  boundedEx false 2 u (boundedEx false 3 u (dividesWith u m (v 2) (v 3)))

def divisionBody : F :=
  zero ≺ v 1 ⟹ existsDiv (v 0) (v 1)
def uniqueBody : F :=
  zero ≺ v 1 ⟹ dividesWith (v 0) (v 1) (v 2) (v 3) ⟹
    dividesWith (v 0) (v 1) (v 4) (v 5) ⟹ v 2 ≐ v 4 ⋏ v 3 ≐ v 5

/-- Free inputs b,d,i at 0,1,2 and output r at 3. -/
def modulus : T := succ zero ⊕ₐ ((v 2 ⊕ₐ succ zero) ⊗ₐ v 1)
def betaGraph : F :=
  v 3 ≼ v 0 ⋏ boundedEx false 4 (v 0) (dividesWith (v 0) modulus (v 4) (v 3))
def betaBody : F :=
  Formula.ex 3 (betaGraph ⋏ Formula.all 5 (betaGraph.inst 3 (v 5) ⟹ v 5 ≐ v 3))
end

namespace Expected
def semiring : Prop := ∀ a ∈ laws, Proves PA (close a)
def least : Prop := ∀ x a, Proves PA (close (leastBody x a))
def division : Prop := Proves PA (close divisionBody) ∧ Proves PA (close uniqueBody)
def beta : Prop := Delta0 betaGraph ∧ Proves PA (close betaBody) ∧
  ∀ ρ, TrueInNat betaGraph ρ ↔ ρ 3 = ρ 0 % (1 + (ρ 2 + 1) * ρ 1)
def standardPA : Prop := letI := standard; Hilbert.Models PA Nat
end Expected
end PC2D1.FND04.PABase
