import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_3
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families
import Mathlib.Topology.UniformSpace.Ascoli

universe u v
namespace PC2D1.TOP01

theorem pointwise_eq_compactOpen_on {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [UniformSpace Y] (A : Set C(X, Y)) (hA : EqOnCompacts (J '' A)) :
    TopologicalSpace.induced (Subtype.val : A → C(X, Y)) (pointwiseTopology X Y) =
      TopologicalSpace.induced (Subtype.val : A → C(X, Y)) ContinuousMap.compactOpen := by
  let F : A → X → Y := J ∘ Subtype.val
  let S : Set (Set X) := {K | IsCompact K}
  have cover : ⋃₀ S = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x => ⟨{x}, isCompact_singleton, Set.mem_singleton x⟩
  have heq : ∀ K ∈ S, EquicontinuousOn F K := by
    intro K hK
    exact (hA K hK).comp (fun f : A => ⟨J f.val, Set.mem_image_of_mem J f.property⟩)
  have hu : Topology.IsInducing (UniformOnFun.ofFun S ∘ F) := by
    constructor
    change TopologicalSpace.induced (Subtype.val : A → C(X, Y)) ContinuousMap.compactOpen = _
    rw [compactOpen_eq_induced, induced_compose]
    rfl
  have hp := (EquicontinuousOn.isInducing_uniformOnFun_iff_pi cover
    (fun _ hK => hK) heq).mp hu
  unfold pointwiseTopology
  rw [induced_compose]
  exact hp.eq_induced.symm

end PC2D1.TOP01
