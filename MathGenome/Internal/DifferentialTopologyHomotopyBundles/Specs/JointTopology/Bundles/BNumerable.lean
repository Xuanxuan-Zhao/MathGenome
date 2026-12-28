import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BNumeration

namespace JointTopology.Bundles.Expected
open Set
universe u v w z

def pullPartition : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type w} {U : ι → Set X} (ρ : PartitionOfUnity ι X univ),
    ρ.IsSubordinate U → ∀ (f : Y → X), Continuous f →
    ∃ τ : PartitionOfUnity ι Y univ, τ.IsSubordinate (fun i => f ⁻¹' U i) ∧
      ∀ i y, τ i y = ρ i (f y)

def pullNumerable : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type w} {U : ι → Set X}, NumerableCover U →
    ∀ (f : Y → X), Continuous f → NumerableCover (fun i => f ⁻¹' U i)

def paracompactNumerable : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {ι : Type w} (U : ι → Set X), (∀ i, IsOpen (U i)) →
    (∀ x, ∃ i, x ∈ U i) → NumerableCover U

def chartPartition : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {ι : Type w} {κ : ι → Type z}
    {U : ι → Set X} (ρ : PartitionOfUnity ι X univ), (∀ i, IsOpen (U i)) →
    ρ.IsSubordinate U → ∀ (V : ∀ i, κ i → Set (U i))
    (σ : ∀ i, PartitionOfUnity (κ i) (U i) univ), (∀ i, (σ i).IsSubordinate (V i)) →
    ∃ τ : PartitionOfUnity (Σ i, κ i) X univ,
      τ.IsSubordinate (fun p => Subtype.val '' V p.1 p.2) ∧
      (∀ i j (x : U i), τ ⟨i,j⟩ x = ρ i x * σ i j x) ∧
      ∀ i j x, x ∉ U i → τ ⟨i,j⟩ x = 0

def interPartition : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {ι : Type w} {κ : Type z}
    {U : ι → Set X} {V : κ → Set X}
    (ρ : PartitionOfUnity ι X univ) (σ : PartitionOfUnity κ X univ),
    ρ.IsSubordinate U → σ.IsSubordinate V →
    ∃ τ : PartitionOfUnity (ι × κ) X univ,
      τ.IsSubordinate (fun p => U p.1 ∩ V p.2) ∧ ∀ i j x, τ (i,j) x = ρ i x * σ j x

def prodPartition : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type w} {κ : Type z} {U : ι → Set X} {V : κ → Set Y}
    (ρ : PartitionOfUnity ι X univ) (σ : PartitionOfUnity κ Y univ),
    ρ.IsSubordinate U → σ.IsSubordinate V →
    ∃ τ : PartitionOfUnity (ι × κ) (X × Y) univ,
      τ.IsSubordinate (fun p => U p.1 ×ˢ V p.2) ∧
      ∀ i j x y, τ (i,j) (x,y) = ρ i x * σ j y

end JointTopology.Bundles.Expected
