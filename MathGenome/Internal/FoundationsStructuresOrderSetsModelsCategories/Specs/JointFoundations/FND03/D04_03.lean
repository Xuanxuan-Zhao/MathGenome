import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_02

namespace JointFoundations.FND03.Sorted
open Filter
universe i
variable {I : Type i} (U : Ultrafilter I)

/-- The ultrapower order on the natural number sort. -/
def hyperNatLE (x y : Star U ℕ) : Prop :=
  ∀ᶠ j in U.toFilter, rep U.toFilter x j ≤ rep U.toFilter y j

def standardTail (n : ℕ) : Set (Star U ℕ) :=
  {x | hyperNatLE U (diagonal U n) x}

/-- Strictly above each constant natural number sequence modulo U. -/
def InfiniteHyperNat (x : Star U ℕ) : Prop :=
  ∀ n : ℕ, ∀ᶠ j in U.toFilter, n < rep U.toFilter x j

end JointFoundations.FND03.Sorted

open JointFoundations.FND03.Sorted
namespace Specs.JointFoundations.FND03.Sorted
universe i

def overflow_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∀ A : Set (Star U ℕ), Internal U A →
      (∀ n, (A ∩ standardTail U n).Nonempty) → ∃ x ∈ A, InfiniteHyperNat U x

def exists_infiniteHyperNat_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∃ x, InfiniteHyperNat U x

def underflow_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∀ A : Set (Star U ℕ), Internal U A →
      (∀ x, InfiniteHyperNat U x → x ∈ A) → ∃ n, standardTail U n ⊆ A

def standardCopy_external_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ¬ Internal U (Set.range (diagonal U (S := ℕ)))

def infiniteInitialSegment_type : Prop :=
  ∀ {I : Type i} (U : Ultrafilter I), CountablyIncomplete U →
    ∀ A : Set (Star U ℕ), Internal U A → (∀ n, diagonal U n ∈ A) →
      ∃ x, InfiniteHyperNat U x ∧ ∀ y, hyperNatLE U y x → y ∈ A

end Specs.JointFoundations.FND03.Sorted
