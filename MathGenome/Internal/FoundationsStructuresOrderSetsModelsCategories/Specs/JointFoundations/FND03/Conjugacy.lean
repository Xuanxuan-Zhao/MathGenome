import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuationOrbit
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace JointFoundations.FND03.Valued.Laws
universe u v w

def closure_conjugacy : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [IsAlgClosure K L] {A : ValuationSubring K} {B D : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    IsValuedEmbedding A D (algebraMap K L) →
    ∃ σ : L ≃ₐ[K] L, IsValuedEmbedding B D σ.toRingEquiv.toRingHom

def extend_valued_embedding : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [IsAlgClosure K L] {E : Type w} [Field E] [IsAlgClosed E]
    {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring E}
    {j : K →+* E}, IsValuedEmbedding A B (algebraMap K L) →
    IsValuedEmbedding A C j →
    ∃ f : L →+* E, IsValuedEmbedding B C f ∧ ∀ x : K, f (algebraMap K L x) = j x

end JointFoundations.FND03.Valued.Laws
