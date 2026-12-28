import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CellTopology
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Unary

open FirstOrder Set JointFoundations.FND03
universe u v w
namespace JointFoundations.FND03

def SetsDecompose (L : Language.{u,v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] (A : Set M) (n : ℕ) : Prop :=
  ∀ S : Set (Set (Power M n)), S.Finite → (∀ D ∈ S, A.Definable L D) →
    ∃ P, Cylindrical L A P ∧ ∀ D ∈ S, Compatible P D

end JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def denseContinuityStep_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {m : ℕ}, 1 ≤ m → (∀ A : Set M, decompositionAt_value L A m) →
    ∀ {A : Set M}, SetsDecompose L A (m+1) →
    ∀ {D : Set (Power M (m+1))} {f : Power M (m+1) → M},
    DefScalar L A D f → IsOpen D →
    A.Definable L {x | x ∈ D ∧ ContinuousAt f x} ∧
    D ⊆ closure {x | x ∈ D ∧ ContinuousAt f x}

def continuityStep_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {m : ℕ}, 1 ≤ m → (∀ k ≤ m, 1 ≤ k → ∀ A : Set M, decompositionAt_value L A k) →
    ∀ {A : Set M}, SetsDecompose L A (m+1) → decompositionAt_value L A (m+1)

end Specs.JointFoundations.FND03
