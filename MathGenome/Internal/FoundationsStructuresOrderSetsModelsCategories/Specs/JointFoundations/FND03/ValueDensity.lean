import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coordinates

namespace JointFoundations.FND03.ValueDensity.Laws
open JointFoundations.FND03.Valued
universe u v

def minimum : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) {p : ℕ} {t : F},
    ValueCoordinate i p t → ∀ c : ℤ →₀ K, c ≠ 0 →
    ∃ n ∈ c.support,
      value B (c.sum fun j a => algebraMap K F a * t ^ j) =
        value B (algebraMap K F (c n) * t ^ n) ∧
      ∀ j ∈ c.support, j ≠ n →
        value B (algebraMap K F (c n) * t ^ n) < value B (algebraMap K F (c j) * t ^ j)

def density : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) {p : ℕ} {t : F},
    ValueCoordinate i p t → ∀ (x : F) (γ : Gamma B), ∃ c : ℤ →₀ K,
      ↑γ < value B (x - c.sum fun j a => algebraMap K F a * t ^ j)

end JointFoundations.FND03.ValueDensity.Laws
