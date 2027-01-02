import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_01

namespace PC2D1.FND05.PowerFactors
open PC2D1.FND04 Arithmetic HilbertSyntax PABase Graph FiniteRecords

def two : T := succ (succ zero)
local infixr:30 " ⟹ " => Formula.imp

/-- All exponents, including the modulus, range over the internal arithmetic. -/
structure Laws (p : F) : Prop where
  base : ∀ x, valid (at2 p x zero (succ zero))
  step : ∀ x i a, valid (at2 p x i a ⟹ at2 p x (succ i) (mul a x))
  sum : ∀ x i j a b, valid (at2 p x i a ⟹ at2 p x j b ⟹ at2 p x (add i j) (mul a b))
  product : ∀ x i j a b, valid (at2 p x i a ⟹ at2 p a j b ⟹ at2 p x (mul i j) b)
  increasing : ∀ i j a b, valid (Arithmetic.lt i j ⟹ at2 p two i a ⟹
    at2 p two j b ⟹ Arithmetic.lt a b)
  factor : valid (at2 p two (v 0) (mul (v 1) (v 2)) ⟹
    Formula.ex 3 (at2 p two (v 3) (v 1)))
  /-- Slots 0–5 name u,m,r,y,y^m,2^r. Slot 6 gives the quotient z. -/
  remainder : valid (Arithmetic.lt zero (v 1) ⟹ Arithmetic.lt (v 2) (v 1) ⟹
    at2 p (v 3) (v 1) (v 4) ⟹ at2 p two (v 2) (v 5) ⟹
    at2 p two (v 0) (mul (v 4) (v 5)) ⟹
    Formula.ex 6 ((at2 p two (v 6) (v 3)).conj (dividesWith (v 0) (v 1) (v 6) (v 2))))

def expected : Prop := ∃ p, binary p (fun x n => x ^ n) ∧ Laws p
end PC2D1.FND05.PowerFactors
