import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability
import Mathlib.ModelTheory.Equivalence

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v

namespace Specs.JointFoundations.FND03

def engelerRyllNardzewskiSvenonius_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    (CategoricalIn_value T (ℵ₀ : Cardinal.{max u v}) ↔
      ∀ n, ∀ p : TypeSpace T n, IsIsolatedType_value p) ∧
    ((∀ n, ∀ p : TypeSpace T n, IsIsolatedType_value p) ↔
      ∀ n, Finite (TypeSpace T n)) ∧
    ((∀ n, Finite (TypeSpace T n)) ↔
      ∀ n : ℕ, Finite (Quotient (T.iffSetoid (α := Fin n) (n := 0))))

end Specs.JointFoundations.FND03
