import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coordinates

namespace JointFoundations.FND03.Valued.Laws
universe u v

def valueCoordinate_tame : Prop :=
  ∀ {K : Type u} [Field K] {F L : Type v} [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring L}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (j : IsValuedEmbedding B C (algebraMap F L))
    (k : IsValuedEmbedding A C (algebraMap K L)) (p : ℕ) (t : F),
    ValueCoordinate i p t → FiniteDimensional F L → FiniteTameConditions j →
    ∃ x : L, ValueCoordinate k p x ∧
      ∃ c : Kˣ, algebraMap F L t = algebraMap K L c.val * x ^ ramificationIndex j

def residueCoordinate_tame : Prop :=
  ∀ {K : Type u} [Field K] {F L : Type v} [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring L}
    (i : IsValuedEmbedding A B (algebraMap K F))
    (j : IsValuedEmbedding B C (algebraMap F L))
    (k : IsValuedEmbedding A C (algebraMap K L)) (p : ℕ) (t : F),
    ResidueCoordinate i p t → FiniteDimensional F L → FiniteTameConditions j →
    ResidueCoordinate k p (algebraMap F L t)

end JointFoundations.FND03.Valued.Laws
