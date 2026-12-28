import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic

namespace Specs.JointFoundations.FND01

universe u v w

/-- Field embeddings are unital ring homomorphisms, automatically injective. -/
def extendEmbedding : Prop :=
  ∀ {F : Type u} {L : Type v} {E : Type w} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed E] (σ : F →+* E),
    ∃ τ : L →+* E, ∀ x : F, τ (algebraMap F L x) = σ x

/-- Preserve the prescribed map on the entire intermediate field. -/
def extendIntermediateEmbedding : Prop :=
  ∀ {F : Type u} {L : Type v} {E : Type w} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed E]
    (M : IntermediateField F L) (j : M →+* E),
    ∃ τ : L →+* E, ∀ x : M, τ (x : L) = j x

end Specs.JointFoundations.FND01
