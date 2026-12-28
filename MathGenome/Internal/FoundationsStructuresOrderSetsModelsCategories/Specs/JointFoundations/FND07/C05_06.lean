import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

namespace Specs.JointFoundations.FND07.C05_06

universe u

def unique_embedding : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    (∀ a : K, 0 < a → ∃ n : ℤ, 0 < n ∧ a < (n : K)) →
    ∃! f : K →+* ℝ, Function.Injective f ∧ Monotone f

end Specs.JointFoundations.FND07.C05_06
