import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinAction
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Ordered lifts of diagonal signs -/

noncomputable section

open scoped BigOperators

namespace Geo0702.DiagonalSignsSpec

open CliffordSpec

abbrev SignVector (n : ℕ) := Fin n → ZMod 2

/-- The ordered product of the selected Clifford basis vectors. -/
def monomial {n : ℕ} (a : SignVector n) : Cl n :=
  ((List.finRange n).map fun i =>
    (ι n (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ (a i).val).prod

abbrev MonomialType := {n : ℕ} → SignVector n → Cl n

/-- Vanishing of the sum in `ZMod 2` expresses even weight. -/
def EvenWeight {n : ℕ} (a : SignVector n) : Prop := (∑ i, a i) = 0

def MonomialMemSpin : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : SignVector n), EvenWeight a →
    ∃ s : SpinGroup n, spinVal s = monomial a

def MonomialDiagonalAction : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (a : SignVector n), EvenWeight a →
    ∀ (s : SpinGroup n), spinVal s = monomial a → ∀ i : Fin n,
      (SpinActionSpec.q n hn s).1 (EuclideanSpace.basisFun (Fin n) ℝ i) =
        ((-1 : ℝ) ^ (a i).val) • EuclideanSpace.basisFun (Fin n) ℝ i

def MonomialMul : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a b : SignVector n), EvenWeight a → EvenWeight b →
    monomial a * monomial b =
      ((-1 : ℝ) ^ (∑ i, ∑ j, if i < j then a i * b j else 0 : ZMod 2).val) •
        monomial (a + b)

end Geo0702.DiagonalSignsSpec
