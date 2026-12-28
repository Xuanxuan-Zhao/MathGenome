import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.OExchange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SatExt

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z
namespace JointFoundations.FND03.Dimension

variable {M : Type w} {n d : ℕ}

def BoxProjection [LinearOrder M] (X : Set (Power M n)) (i : Fin d → Fin n) : Prop :=
  ∃ a b : Power M d, (∀ j, a j < b j) ∧
    ∀ y : Power M d, (∀ j, a j < y j ∧ y j < b j) → ∃ x ∈ X, x ∘ i = y

def projections [LinearOrder M] (X : Set (Power M n)) : Set ℕ :=
  {k | ∃ i : Fin k → Fin n, Function.Injective i ∧ BoxProjection X i}

variable (L : Language.{u,v}) [L.Structure M] (A : Set M)

noncomputable def threshold : Cardinal.{max u v w} :=
  max (lift.{max u v} #A) (max ℵ₀ (lift.{w} L.card))

def Large (κ : Cardinal.{z}) : Prop :=
  lift.{z} (threshold L A) < lift.{max u v w} κ

variable [LinearOrder M] [TopologicalSpace M] [OrderTopology M]

def Partition (X : Set (Power M n)) (P : Set (Set (Power M n))) : Prop :=
  P.Finite ∧ ⋃₀ P = X ∧ P.PairwiseDisjoint id ∧ ∀ C ∈ P, ∃ F, Cell L A C F

def counts (P : Set (Set (Power M n))) : Set ℕ :=
  {k | ∃ C ∈ P, ∃ F, Cell L A C F ∧ F.ncard = k}

def Geometric (X : Set (Power M n)) (k : ℕ) : Prop :=
  IsGreatest (projections X) k ∧
  (∃ P, Cylindrical L A P ∧ Compatible P X) ∧
  ∀ P, Partition L A X P → IsGreatest (counts L A P) k

end JointFoundations.FND03.Dimension
open JointFoundations.FND03 JointFoundations.FND03.Dimension
namespace Specs.JointFoundations.FND03

def closureExchange_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M] [Nonempty M], OMinimal L M →
    (∀ A : Set M, acl_value L A = dcl L A) ∧ IsPregeometryOn univ (dcl L (M := M))

def saturatedDimension_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [Nonempty M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {X : Set (Power M n)}, A.Definable L X → X.Nonempty →
    ∀ {κ : Cardinal.{z}}, Large L A κ → IsSaturated_value L M κ →
    ∃ k, Geometric L A X k ∧ IsGreatest (tupleRank_value L A '' X) k

def extensionDimension_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {X : Set (Power M n)}, A.Definable L X → X.Nonempty →
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (_ : LinearOrder N) (_ : TopologicalSpace N) (_ : OrderTopology N)
      (e : M ↪ₑ[L] N) (κ : Cardinal.{max u v w}) (Y : Set (Power N n)) (k : ℕ),
      StrictMono e ∧ OMinimal L N ∧ Large L (e '' A) κ ∧ IsSaturated_value L N κ ∧
      (e '' A).Definable L Y ∧ (∀ x, e ∘ x ∈ Y ↔ x ∈ X) ∧
      (∀ d (i : Fin d → Fin n), BoxProjection X i ↔ BoxProjection Y i) ∧
      (∀ P, Partition L A X P → ∃ f : Set (Power M n) → Set (Power N n),
        Partition L (e '' A) Y (f '' P) ∧ ∀ C ∈ P,
          (∀ x, e ∘ x ∈ f C ↔ x ∈ C) ∧ ∀ F, Cell L A C F → Cell L (e '' A) (f C) F) ∧
      Geometric L A X k ∧ Geometric L (e '' A) Y k ∧ IsGreatest (tupleRank_value L (e '' A) '' Y) k

end Specs.JointFoundations.FND03
