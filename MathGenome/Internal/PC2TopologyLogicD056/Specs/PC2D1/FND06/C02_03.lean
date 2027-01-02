import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C02_03.Expected
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic
universe u

def analytic_iff_closed_scheme : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X),
    analytic A ↔ ∃ F : Word ℕ → Set X, (∀ s, IsClosed (F s)) ∧
      A = ⋃ a : Baire, ⋂ n : ℕ, F (initial a n)

def analytic_iff_tree : Prop :=
  ∀ A : Set Baire, analytic A ↔ ∃ T : Baire → PC2D1.FND05.SequenceTrees.Tree ℕ,
    (∀ (t : Word ℕ) (x y : Baire), initial x t.length = initial y t.length →
      (t ∈ (T x).val ↔ t ∈ (T y).val)) ∧
    ∀ x, x ∈ A ↔ (body (T x)).Nonempty

end PC2D1.FND06.C02_03.Expected
