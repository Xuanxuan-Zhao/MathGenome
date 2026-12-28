import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Unary

open FirstOrder Set JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def unaryMonotonicity_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A D : Set M} {f : M → M}, A.Definable₂ L (UnaryGraph D f) →
    ∃ P : Set (Set M), P.Finite ∧ ⋃₀ P = D ∧ P.PairwiseDisjoint id ∧
      ∀ S ∈ P, A.Definable₁ L S ∧ LinePiece S ∧ ContinuousOn f S ∧
        ((∀ x ∈ S, ∀ y ∈ S, f x = f y) ∨ StrictMonoOn f S ∨ StrictAntiOn f S)

def cellDecomposition_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ (A : Set M) (n : ℕ), decompositionAt_value L A n

def uniformFiniteness_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M],
    OMinimal L M → ∀ (A : Set M) (m : ℕ), uniformFinitenessAt_value L A m

end Specs.JointFoundations.FND03
