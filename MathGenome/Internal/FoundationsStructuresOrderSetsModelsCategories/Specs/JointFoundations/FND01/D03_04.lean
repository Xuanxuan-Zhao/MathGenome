import Mathlib.FieldTheory.AlgebraicClosure

namespace Specs.JointFoundations.FND01.D03_04

def closuresIsomorphic : Prop :=
    ∀ (F L M : Type*) [Field F] [Field L] [Field M]
      [Algebra F L] [Algebra F M] [IsAlgClosure F L] [IsAlgClosure F M],
      Nonempty (L ≃ₐ[F] M)

def largestAlgebraicIntermediateField : Prop :=
    ∀ (F E : Type*) [Field F] [Field E] [Algebra F E],
      (∀ x : E, x ∈ algebraicClosure F E ↔ IsAlgebraic F x) ∧
      Algebra.IsAlgebraic F (algebraicClosure F E) ∧
      ∀ K : IntermediateField F E, Algebra.IsAlgebraic F K → K ≤ algebraicClosure F E

def relativeClosureIsAlgClosure : Prop :=
    ∀ (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E],
      IsAlgClosure F (algebraicClosure F E)

end Specs.JointFoundations.FND01.D03_04
