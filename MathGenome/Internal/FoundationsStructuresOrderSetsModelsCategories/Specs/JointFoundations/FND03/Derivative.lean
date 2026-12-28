import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace
import Mathlib.Topology.CantorBendixson
import Mathlib.Topology.Compactness.CountablyCompact

open FirstOrder FirstOrder.Language CantorBendixson
universe u v w z

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

noncomputable def cbStage_value (X : Type w) [TopologicalSpace X] (a : Ordinal.{z}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ => Set X) a Set.univ
    (fun _ s => relDerivedSet s) (fun b _ f => ⋂ i : Set.Iio b, f i i.property)

def HasCBRank_value {X : Type w} [TopologicalSpace X] (x : X) (a : Ordinal.{z}) : Prop :=
  x ∈ cbStage_value X a ∧ x ∉ cbStage_value X (a + 1)

def HasInfiniteCBRank_value {X : Type w} [TopologicalSpace X] (x : X) : Prop :=
  ∀ a : Ordinal.{w}, x ∈ cbStage_value X a

def cbStage_type := ∀ (X : Type w) [TopologicalSpace X], Ordinal.{z} → Set X
def HasCBRank_type := ∀ {X : Type w} [TopologicalSpace X], X → Ordinal.{z} → Prop
def HasInfiniteCBRank_type := ∀ {X : Type w} [TopologicalSpace X], X → Prop

def rankGEOver_iff_meets_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M)
    {n : ℕ} (φ : TupleFormula L[[A]] n) (a : Ordinal.{z}),
    rankGEOver_value L A {x : Fin n → M | φ.Realize x} a ↔
    (typeBasic (namedTheory L A) φ ∩ cbStage_value (TypesOver L A n) a).Nonempty

def mem_cbStage_iff_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] {A : Set M}
    {n : ℕ} (p : TypesOver L A n) (a : Ordinal.{z}),
    p ∈ cbStage_value (TypesOver L A n) a ↔
      ∀ φ : TupleFormula L[[A]] n, Formula.equivSentence φ ∈ p.toTheory →
        rankGEOver_value L A {x : Fin n → M | φ.Realize x} a

end Specs.JointFoundations.FND03
