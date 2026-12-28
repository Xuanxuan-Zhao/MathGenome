import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D03_02

namespace JointFoundations.FND01

universe u v w

variable {F : Type u} {L : Type v} {E : Type w} [Field F] [Field L] [Field E]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed E]

theorem extendEmbedding (σ : F →+* E) :
    ∃ τ : L →+* E, ∀ x : F, τ (algebraMap F L x) = σ x := by
  let : Algebra F E := σ.toAlgebra
  let f : L →ₐ[F] E := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

theorem extendIntermediateEmbedding (M : IntermediateField F L) (j : M →+* E) :
    ∃ τ : L →+* E, ∀ x : M, τ (x : L) = j x := by
  have : Algebra.IsAlgebraic M L := IntermediateField.isAlgebraic_tower_top
  exact extendEmbedding (L := L) j

end JointFoundations.FND01
