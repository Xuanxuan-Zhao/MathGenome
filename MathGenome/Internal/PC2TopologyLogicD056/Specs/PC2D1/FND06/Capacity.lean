import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

open scoped ENNReal
namespace PC2D1.FND06.Capacity.Expected

universe u

/-- FND06-C03-08, capacity assertion. The value at ∅ may be positive. -/
def analytic_capacitable : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (c : Set X → ℝ≥0∞),
    Monotone c →
    (∀ E : ℕ → Set X, Monotone E → c (⋃ n, E n) = ⨆ n, c (E n)) →
    (∀ K : Set X, IsCompact K → c K < ⊤) →
    (∀ K : Set X, IsCompact K → c K = sInf (c '' {U : Set X | K ⊆ U ∧ IsOpen U})) →
    ∀ A : Set X, Analytic.analytic A →
      c A = sSup (c '' {K : Set X | K ⊆ A ∧ IsCompact K})

end PC2D1.FND06.Capacity.Expected
