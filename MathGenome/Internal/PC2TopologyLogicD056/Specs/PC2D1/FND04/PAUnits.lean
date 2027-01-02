import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PABase

namespace PC2D1.FND04.PAUnits
open Arithmetic HilbertSyntax PABase
local infixl:65 " +ₜ " => Arithmetic.add
local infixl:70 " *ₜ " => Arithmetic.mul
local infix:50 " ≐ " => Formula.equal
local infix:50 " ≼ " => Arithmetic.le
local infix:50 " ≺ " => Arithmetic.lt
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
def one : T := succ zero
-- Inputs use variables 0 through 4. Auxiliary binders are above these.
def divides (d a : T) : F := .ex 7 (a ≐ v 7 *ₜ d)
def primeTo (a b : T) : F :=
  .all 6 (divides (v 6) a ⟹ divides (v 6) b ⟹ v 6 ≐ one)
def combination (a b g : T) : F :=
  .ex 8 (.ex 9 (.ex 10 (.ex 11
    (v 8 *ₜ a +ₜ v 9 *ₜ b ≐ g +ₜ (v 10 *ₜ a +ₜ v 11 *ₜ b)))))
def congruent (a c b : T) : F :=
  .ex 8 (.ex 9 (a +ₜ v 8 *ₜ b ≐ c +ₜ v 9 *ₜ b))
def unitMod (a b : T) : F := .ex 5 (congruent (v 5 *ₜ a) one b)
def large (l k d : T) : F :=
  k ≺ d ⋏ Formula.all 5 (zero ≺ v 5 ⟹ v 5 ≼ l ⟹ divides (v 5) d)
def modAt (i d : T) : T := one +ₜ ((i +ₜ one) *ₜ d)
def bezoutBody : F :=
  zero ≺ v 0 ⟹ zero ≺ v 1 ⟹ primeTo (v 0) (v 1) ⟹ combination (v 0) (v 1) one
def inverseBody : F :=
  zero ≺ v 0 ⟹ zero ≺ v 1 ⟹ primeTo (v 0) (v 1) ⟹
    Formula.ex 2 (v 2 ≺ v 1 ⋏ congruent (v 2 *ₜ v 0) one (v 1))
def productBody : F :=
  unitMod (v 0) (v 1) ⟹ unitMod (v 2) (v 1) ⟹ unitMod (v 0 *ₜ v 2) (v 1)
def largeBody : F := .ex 2 (large (v 0) (v 1) (v 2))
def pairBody : F :=
  large (v 0) (v 1) (v 2) ⟹ v 3 ≺ v 4 ⟹ v 4 ≺ v 0 ⟹
    primeTo (modAt (v 3) (v 2)) (modAt (v 4) (v 2))
namespace Expected
def bezout : Prop := Proves PA (close bezoutBody)
def inverse : Prop := Proves PA (close inverseBody)
def product : Prop := Proves PA (close productBody)
def largeExists : Prop := Proves PA (close largeBody)
def pairwise : Prop := Proves PA (close pairBody)
end Expected
end PC2D1.FND04.PAUnits
