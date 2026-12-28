import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_01

namespace JointFoundations.FND03.Sorted
universe i

/-- Countable incompleteness, with the first large set indexed by zero. -/
def CountablyIncomplete {I : Type i} (U : Ultrafilter I) : Prop :=
  ∃ E : ℕ → Set I, Antitone E ∧ (∀ n, E n ∈ U) ∧ (⋂ n, E n) = ∅

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted
namespace Specs.JointFoundations.FND03.Sorted
universe i w k

def countableSaturation_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∀ {S : Type w} [Nonempty S] {κ : Type k} [Countable κ]
      (A : κ → Set (Star U S)), (∀ a, Internal U (A a)) →
      (∀ t : Finset κ, ∃ x, ∀ a ∈ t, x ∈ A a) → (⋂ a, A a).Nonempty

def natCountablyIncomplete_type : Prop :=
  ∀ (U : Ultrafilter ℕ), (∀ n, U ≠ pure n) → CountablyIncomplete U

def natCountableSaturation_type : Prop :=
  ∀ (U : Ultrafilter ℕ), (∀ n, U ≠ pure n) →
    ∀ {S : Type w} [Nonempty S] {κ : Type k} [Countable κ]
      (A : κ → Set (Star U S)), (∀ a, Internal U (A a)) →
      (∀ t : Finset κ, ∃ x, ∀ a ∈ t, x ∈ A a) → (⋂ a, A a).Nonempty

end Specs.JointFoundations.FND03.Sorted
