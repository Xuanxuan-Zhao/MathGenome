import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecordExist
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.QSeparation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_06
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PC2D1.FND05.NonstandardSeparator
open FND04 Arithmetic HilbertSyntax PABase PARecordExist PAUnits Enumeration
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

/-- Slot 0 is length. Slots 1,2 code the products P₀ through P_length,
3 is the final product, 4 the simultaneous solution, 5 the index, 6 its product. -/
def stage (a : F) : F :=
  let rd := readAt (v 1) (v 2)
  let g := a.subst (fun _ => v 5)
  let m := succ (v 6)
  .ex 1 (.ex 2 (.ex 3 (.ex 4 (
    rd zero one ⋏ rd (v 0) (v 3) ⋏ Arithmetic.lt zero (v 3) ⋏
    Formula.all 5 (Arithmetic.lt (v 5) (v 0) ⟹ Formula.ex 6 (
      rd (v 5) (v 6) ⋏ rd (succ (v 5)) (mul (v 6) m) ⋏
      divides m (v 3) ⋏ (g ⟹ congruent (v 4) zero m) ⋏
      (g.neg ⟹ congruent (v 4) one m)))))))

def Spec.internal : Prop :=
  ∀ a : F, Proves PA (close (stage a))

def num [(lang []).Structure ℕ] (n : ℕ) : ℕ :=
  (numeral (P := []) n).realize (fun _ => 0)

def test [(lang []).Structure ℕ] (u d : ℕ) : Prop :=
  ∃ q : ℕ, u = (mul (v 0) (v 1)).realize (fun i => if i = 0 then q else d)

def Spec.separator : Prop :=
  ∃ m : ℕ → ℕ, Primrec m ∧ Computable m ∧ m 0 = 2 ∧
    (∀ j, m (j+1) = 1 + ∏ i ∈ Finset.range (j+1), m i) ∧
    (∀ n, 1 < m n) ∧
    ∀ [s : (lang []).Structure ℕ], Hilbert.Models PA ℕ →
      (∃ b : ℕ, ∀ n, b ≠ num n) →
      ∃ u : ℕ, Separator A₀ A₁ {n | test u (num (m n))}
end PC2D1.FND05.NonstandardSeparator
