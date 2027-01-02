import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Families
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_4
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.PointCompact

universe u v

namespace PC2D1.TOP01

/-- Compact coordinate closures suffice for compactness in the full product. -/
theorem isCompact_productClosure {X : Type u} [TopologicalSpace X]
    {Y : Type v} [UniformSpace Y] [T2Space Y] (F : Set C(X, Y))
    (h : ∀ x : X, IsCompact (closure ((fun f : C(X, Y) => f x) '' F))) :
    IsCompact (productClosure F) := by
  let L : X → Set Y := fun x => closure ((fun f : C(X, Y) => f x) '' F)
  have hprod : IsCompact (Set.pi Set.univ L) :=
    compactProductSet (X := fun _ : X => Y) (K := L) h
  have hsub : J '' F ⊆ Set.pi Set.univ L := by
    rintro _ ⟨f, hf, rfl⟩ x _
    exact subset_closure (Set.mem_image_of_mem (fun g : C(X, Y) => g x) hf)
  exact hprod.of_isClosed_subset isClosed_closure (closure_minimal hsub (closedOfCompact hprod))

end PC2D1.TOP01
