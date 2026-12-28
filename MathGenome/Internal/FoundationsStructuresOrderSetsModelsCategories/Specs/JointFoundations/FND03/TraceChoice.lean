import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePart

namespace JointFoundations.FND03.Valued.Laws
universe u v

/-- D06.5. The automorphism j witnesses the minimum of the coefficient values. -/
def trace_choice : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    Henselian A → FiniteTameConditions h →
    ∀ d : (L ≃ₐ[K] L) → L, (∀ σ, d σ ≠ 0) →
    ∃ (a : L) (j : L ≃ₐ[K] L), a ≠ 0 ∧
      (∀ σ, value B (d j) ≤ value B (d σ)) ∧
      value B (∑ σ : L ≃ₐ[K] L, σ a * d σ) = value B a + value B (d j)

end JointFoundations.FND03.Valued.Laws
