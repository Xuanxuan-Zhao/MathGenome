import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Integral

namespace Specs.JointFoundations.FND01

universe u v w

def finiteDimensional_adjoin_of_algebraic : Prop :=
  ∀ (F : Type u) (E : Type w) [Field F] [Field E] [Algebra F E]
    (S : Set E), S.Finite → (∀ x ∈ S, IsAlgebraic F x) →
    FiniteDimensional F (IntermediateField.adjoin F S)

def isAlgebraic_of_tower : Prop :=
  ∀ (F : Type u) (L : Type v) (E : Type w) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [Algebra.IsAlgebraic F L] (x : E), IsAlgebraic L x → IsAlgebraic F x

def algebraic_extension_trans : Prop :=
  ∀ (F : Type u) (L : Type v) (E : Type w) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic L E], Algebra.IsAlgebraic F E

end Specs.JointFoundations.FND01
