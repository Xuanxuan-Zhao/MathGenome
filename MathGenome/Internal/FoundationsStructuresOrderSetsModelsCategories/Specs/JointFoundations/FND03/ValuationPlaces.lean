import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AlgebraicValues
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

namespace JointFoundations.FND03.Valued.Laws
universe u v

def integral_iff_conjugates : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) → ∀ x : L,
    x ∈ integralClosure A L ↔ ∀ σ : L ≃ₐ[K] L, σ x ∈ B

def place_localization : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∃ p : Ideal (integralClosure A L), p.IsMaximal ∧
      (∀ a : integralClosure A L, a ∈ p ↔ B.valuation (a : L) < 1) ∧
      ∀ x : L, x ∈ B ↔ ∃ y : integralClosure A L, y ∉ p ∧ x * (y : L) ∈ integralClosure A L

end JointFoundations.FND03.Valued.Laws
