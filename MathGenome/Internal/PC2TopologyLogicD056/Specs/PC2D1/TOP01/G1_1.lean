import MathGenome.Internal.PointSetTopology.D10Topology.Ch05.Ultrafilters

open Set
open scoped Topology
universe u

namespace Specs.PC2D1.TOP01

def familyPredicate := {X : Type u} → Set (Set X) → Prop

def properFamily {X : Type u} (A : Set (Set X)) : Prop :=
  univ ∈ A ∧ ∅ ∉ A ∧ (∀ S ∈ A, ∀ T ∈ A, S ∩ T ∈ A) ∧
    (∀ S ∈ A, ∀ T, S ⊆ T → T ∈ A)

def ultraFamily {X : Type u} (A : Set (Set X)) : Prop :=
  properFamily A ∧ ∀ B : Set (Set X), properFamily B → A ⊆ B → B = A

def hasFIP {X : Type u} (A : Set (Set X)) : Prop :=
  ∀ B : Set (Set X), B ⊆ A → B.Finite → (⋂₀ B).Nonempty

def convergenceType := {X : Type u} → [TopologicalSpace X] → Set (Set X) → X → Prop

def converges {X : Type u} [TopologicalSpace X] (A : Set (Set X)) (x : X) : Prop :=
  ∀ N : Set X, N ∈ 𝓝 x → N ∈ A

def properFamily_iff_filter : Prop :=
  ∀ {X : Type u} (A : Set (Set X)), properFamily A ↔ ∃! F : Filter X, F.sets = A ∧ F.NeBot

def finite_intersections : Prop :=
  ∀ {X : Type u} (A : Set (Set X)), properFamily A →
    ∀ B : Set (Set X), B ⊆ A → B.Finite → ⋂₀ B ∈ A

def no_properFamily : Prop :=
  ∀ {X : Type u} [IsEmpty X] (A : Set (Set X)), ¬ properFamily A

def ultraFamily_iff_ultrafilter : Prop :=
  ∀ {X : Type u} (A : Set (Set X)), ultraFamily A ↔
    ∃! U : Ultrafilter X, U.toFilter.sets = A

def isUltrafilter_iff_bundled : Prop :=
  ∀ {X : Type u} (F : Filter X), D10Topology.Ch05.IsUltrafilter F ↔
    ∃ U : Ultrafilter X, U.toFilter = F

def converges_iff_le : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (F : Filter X) (x : X), converges F.sets x ↔ F ≤ 𝓝 x

def hasFIP_iff : Prop :=
  ∀ {X : Type u} (A : Set (Set X)), hasFIP A ↔ D10Topology.Ch05.HasFIP A

end Specs.PC2D1.TOP01
