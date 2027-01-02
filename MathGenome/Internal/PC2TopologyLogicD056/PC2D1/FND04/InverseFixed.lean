import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InverseFixed

namespace PC2D1.FND04

universe u v

variable {V : Type u} {W : Type v} (π : V → W)
  (F : Set W →o Set W) (G : Set V →o Set V)
  (comm : ∀ A : Set W, π ⁻¹' (F A) = G (π ⁻¹' A))

include comm

theorem preimage_lfp : π ⁻¹' F.lfp = G.lfp := by
  apply le_antisymm
  · -- The universal condition in kernImage holds vacuously on empty fibers.
    have counit : π ⁻¹' (Set.kernImage π G.lfp) ⊆ G.lfp :=
      Set.subset_kernImage_iff.mp Set.Subset.rfl
    apply Set.subset_kernImage_iff.mp
    apply F.lfp_le
    apply Set.subset_kernImage_iff.mpr
    rw [comm]
    exact (G.mono counit).trans G.map_lfp.le
  · apply G.lfp_le_fixed
    rw [← comm, F.map_lfp]

theorem preimage_gfp : π ⁻¹' F.gfp = G.gfp := by
  apply le_antisymm
  · apply G.le_gfp
    rw [← comm, F.map_gfp]
  · have unit : G.gfp ⊆ π ⁻¹' (π '' G.gfp) :=
      Set.image_subset_iff.mp Set.Subset.rfl
    apply Set.image_subset_iff.mp
    apply F.le_gfp
    apply Set.image_subset_iff.mpr
    rw [comm]
    exact G.map_gfp.ge.trans (G.mono unit)

end PC2D1.FND04
