import Mathlib.FieldTheory.AlgebraicClosure

namespace JointFoundations.FND01.D03_04

theorem closuresIsomorphic :
    ∀ (F L M : Type*) [Field F] [Field L] [Field M]
      [Algebra F L] [Algebra F M] [IsAlgClosure F L] [IsAlgClosure F M],
      Nonempty (L ≃ₐ[F] M) := by
  intro F L M _ _ _ _ _ _ _
  exact ⟨IsAlgClosure.equiv F L M⟩

theorem largestAlgebraicIntermediateField :
    ∀ (F E : Type*) [Field F] [Field E] [Algebra F E],
      (∀ x : E, x ∈ algebraicClosure F E ↔ IsAlgebraic F x) ∧
      Algebra.IsAlgebraic F (algebraicClosure F E) ∧
      ∀ K : IntermediateField F E, Algebra.IsAlgebraic F K → K ≤ algebraicClosure F E := by
  intro F E _ _ _
  refine ⟨fun _ => mem_algebraicClosure_iff, algebraicClosure.isAlgebraic F E, ?_⟩
  intro K hK
  exact le_algebraicClosure F E K

theorem relativeClosureIsAlgClosure :
    ∀ (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E],
      IsAlgClosure F (algebraicClosure F E) := by
  intro F E _ _ _ _
  exact algebraicClosure.isAlgClosure F E

end JointFoundations.FND01.D03_04
