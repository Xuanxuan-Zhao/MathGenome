import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuationPlaces

namespace JointFoundations.FND03.Valued.Laws
universe u v

def separate_maximal : Prop :=
  ∀ {R : Type u} [CommRing R] {ι : Type v} [Finite ι]
    (p : Ideal R) (q : ι → Ideal R), p.IsMaximal →
    (∀ i, (q i).IsMaximal) → (∀ i, p ≠ q i) →
    ∃ b : R, b ∈ p ∧ ∀ i, 1 - b ∈ q i

def finite_galois_conjugacy : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K}
    {B D : ValuationSubring L}, IsValuedEmbedding A B (algebraMap K L) →
    IsValuedEmbedding A D (algebraMap K L) →
    ∃ σ : L ≃ₐ[K] L, IsValuedEmbedding B D σ.toRingEquiv.toRingHom

end JointFoundations.FND03.Valued.Laws
