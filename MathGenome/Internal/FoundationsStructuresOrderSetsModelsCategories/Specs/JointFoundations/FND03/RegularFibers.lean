import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CellTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Planar

open FirstOrder Set Filter Topology
universe u v w
namespace JointFoundations.FND03

/-- A single length and a continuous strictly ordered enumeration on a neighborhood.
The empty enumeration has length zero. -/
def RegularFiber {X : Type*} {M : Type w} [TopologicalSpace X] [LinearOrder M]
    [TopologicalSpace M] (S : X → Set M) (a : X) : Prop :=
  ∃ (k : ℕ) (f : Fin k → X → M), ∀ᶠ x in 𝓝 a,
    (∀ i, ContinuousAt (f i) x) ∧ StrictMono (fun i => f i x) ∧
      ∀ y, y ∈ S x ↔ ∃ i, y = f i x

abbrev vertical {M : Type w} {m : ℕ} (Y : Set (Power M (m+1))) (x : Power M m) :=
  {y : M | Fin.snoc x y ∈ Y}

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def regularDefinable_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {m : ℕ} {Y : Set (Power M (m+1))}, A.Definable L Y →
      (∀ x, (vertical Y x).Finite) → A.Definable L {x | RegularFiber (vertical Y) x}

def regularDense_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {m : ℕ}, 2 ≤ m → decompositionAt_value L A m →
    (∀ n < m, uniformFinitenessAt_value L (univ : Set M) n) →
    ∀ {Y : Set (Power M (m+1))}, A.Definable L Y →
      (∀ x, (vertical Y x).Finite) → Dense {x | RegularFiber (vertical Y) x}

end Specs.JointFoundations.FND03
