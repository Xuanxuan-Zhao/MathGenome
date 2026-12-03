import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantCalculations

/-! The finite and stable calculations over the two-element field in B10. -/

namespace KTheoryFoundations.Specs.FiniteLinearGroupOverTwo

open scoped Matrix

/-- Nonzero column vectors of length two over the field of two elements. -/
abbrev NonzeroColumn := {x : Fin 2 → ZMod 2 // x ≠ 0}

def NonzeroColumnCard : Prop := Nat.card NonzeroColumn = 3

def FiniteGLCard : Prop := Nat.card (StableLinear.FiniteGL (ZMod 2) 2) = 6

/-- The units `{1, -1}` of the integers model the cyclic sign group of order two. -/
def SignGroupCard : Prop := Nat.card ℤˣ = 2

/-- The action on the three nonzero columns is an isomorphism onto their symmetric
group, and its sign induces the isomorphism on the abelianization. -/
def ColumnActionAndSign : Prop :=
  ∃ action : StableLinear.FiniteGL (ZMod 2) 2 ≃* Equiv.Perm NonzeroColumn,
    (∀ (A : StableLinear.FiniteGL (ZMod 2) 2) (x : NonzeroColumn),
      (action A x).val = A.val *ᵥ x.val) ∧
    ∃ ab : Abelianization (StableLinear.FiniteGL (ZMod 2) 2) ≃* ℤˣ,
      ∀ A : StableLinear.FiniteGL (ZMod 2) 2,
        ab (Abelianization.of A) = Equiv.Perm.sign (action A)

def StableKOneTrivial : Prop :=
  DeterminantCalculations.DeterminantEquivalence (ZMod 2) ∧
    Subsingleton (AbsoluteKOne.KOne (ZMod 2))

end KTheoryFoundations.Specs.FiniteLinearGroupOverTwo
