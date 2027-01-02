import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.ClosureEq
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_1

universe u v
namespace PC2D1.TOP01

/-- Lemma 4.4. The closure is taken in the product of all maps. -/
theorem pointwiseClosure_on_compacts
    {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y]
    {A : Set (X → Y)} (hA : EqOnCompacts A) :
    EqOnCompacts (closure A) ∧ (IsKSpace X → ∀ g ∈ closure A, Continuous g) := by
  refine ⟨ClosureEq.eqOnCompacts_closure hA, ?_⟩
  intro hX g hg
  apply (continuous_iff_compact_restrictions hX g).mpr
  intro K hK
  exact (ClosureEq.continuousOn_of_mem_closure hA hg hK).domRestrict

end PC2D1.TOP01
