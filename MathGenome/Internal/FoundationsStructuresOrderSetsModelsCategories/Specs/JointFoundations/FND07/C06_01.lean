import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData

namespace Specs.JointFoundations.FND07

universe u

def scottTopology_axioms : Prop :=
  ∀ (P : Type u) [PartialOrder P], IsDcpo P →
    letI := Topology.scott P Set.univ
    (∀ U : Set P, IsOpen U ↔ IsUpperSet U ∧
      ∀ D : Set P, Dir D → ∀ x : P, IsJoin D x → x ∈ U → (D ∩ U).Nonempty) ∧
    IsOpen (∅ : Set P) ∧ IsOpen (Set.univ : Set P) ∧
    (∀ U V : Set P, IsOpen U → IsOpen V → IsOpen (U ∩ V)) ∧
    (∀ S : Set (Set P), (∀ U ∈ S, IsOpen U) → IsOpen (⋃₀ S))

def scottClosed_iff : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ C : Set P,
    @IsClosed P (Topology.scott P Set.univ) C ↔ IsLowerSet C ∧
      ∀ D : Set P, D ⊆ C → Dir D → ∀ x : P, IsJoin D x → x ∈ C

def scottClosure_singleton : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ y : P,
    @closure P (Topology.scott P Set.univ) {y} = principalLower y

def mem_scottClosure_singleton_iff : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ x y : P,
    x ∈ @closure P (Topology.scott P Set.univ) {y} ↔ x ≤ y

def scottT0 : Prop :=
  ∀ (P : Type u) [PartialOrder P], IsDcpo P → @T0Space P (Topology.scott P Set.univ)

def scottClosure_directed : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ D : Set P, Dir D →
    ∀ x : P, IsJoin D x → @closure P (Topology.scott P Set.univ) D = principalLower x

end Specs.JointFoundations.FND07
