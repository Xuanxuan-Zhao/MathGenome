import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.ClosureEq

universe u v
namespace PC2D1.TOP01.ClosureEq

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y]
  {A : Set (X → Y)}

/-- Take closure in the product of all maps, keeping the same compact test set. -/
theorem eqOnCompacts_closure (hA : EqOnCompacts A) : EqOnCompacts (closure A) := by
  intro K hK
  exact Set.EquicontinuousOn.closure (hA K hK)

/-- Every member of the product closure is continuous on each compact subset. -/
theorem continuousOn_of_mem_closure (hA : EqOnCompacts A) {g : X → Y}
    (hg : g ∈ closure A) {K : Set X} (hK : IsCompact K) : ContinuousOn g K :=
  Set.EquicontinuousOn.continuousOn_of_mem (eqOnCompacts_closure hA K hK) hg

end PC2D1.TOP01.ClosureEq
