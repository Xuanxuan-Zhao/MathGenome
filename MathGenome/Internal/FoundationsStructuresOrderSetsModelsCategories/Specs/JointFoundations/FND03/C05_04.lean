import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Geometry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Degree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Ambient

open FirstOrder FirstOrder.Language Set Cardinal JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def rankOneMinimal_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{z}}, IsSaturated_value L M κ →
    ∀ {n : ℕ} (δ : TupleFormula L (n+1)) (c : Fin n → M),
    (unarySolutions δ c).Infinite →
    (HasMorleyDegree_value L {a : Fin 1 → M | a 0 ∈ unarySolutions δ c} 1 1 ↔
      StronglyMinimal_value δ c)

/-- Every restriction, including the whole locus and its trace on a model. -/
def minimalGeometry_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} {δ : TupleFormula L (n+1)} {c : Fin n → M},
    StronglyMinimal_value δ c → ∀ E ⊆ unarySolutions δ c,
    let cl := fun X : Set M => acl_value L (X ∪ range c) ∩ E
    IsPregeometryOn E cl ∧ (∃ B, ClBasis_value cl E B) ∧
    (∀ B C, ClBasis_value cl E B → ClBasis_value cl E C → #B = #C) ∧
    ∀ {k : ℕ} (a b : Fin k → M),
      range a ⊆ E → range b ⊆ E → Function.Injective a → Function.Injective b →
      ClIndependent_value cl (range a) → ClIndependent_value cl (range b) →
      (namedTheory L (range c)).typeOf a = (namedTheory L (range c)).typeOf b

def modelClosure_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : N ↪ₑ[L] M)
    {n : ℕ} (δ : TupleFormula L (n+1)) (c : Fin n → M), range c ⊆ range e →
    ∀ X ⊆ range e, acl_value L (X ∪ range c) ∩ unarySolutions δ c =
      acl_value L (X ∪ range c) ∩ (unarySolutions δ c ∩ range e)

end Specs.JointFoundations.FND03
