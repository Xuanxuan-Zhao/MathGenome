import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.PartitionOfUnity

namespace Specs.JointGeometry.GEO13_UniversalClassifying_CWNumerability

open Set Function
universe u v

/-- Hausdorff CW complexes are paracompact, with no restriction on the number of cells. -/
def cwParacompactType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (univ : Set X)],
    ParacompactSpace X

/-- Each level is a disjoint union of open pieces, grouped by the original cover index.
The closed support at that level lies in the union of these pieces. -/
def cwBundleNumerableType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (univ : Set X)]
    {ι : Type v} (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i) = univ →
    ∃ (ρ : PartitionOfUnity ℕ X univ) (W : ℕ → ι → Set X),
      (∀ n i, IsOpen (W n i)) ∧
      (∀ n, Pairwise (Disjoint on W n)) ∧
      (∀ n i, W n i ⊆ U i) ∧
      ρ.IsSubordinate (fun n ↦ ⋃ i, W n i)

end Specs.JointGeometry.GEO13_UniversalClassifying_CWNumerability
