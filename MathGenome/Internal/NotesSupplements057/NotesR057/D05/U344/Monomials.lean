import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U344.Monomials
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Kernel

/-! R057-D05-344. Coordinate deletion in the exterior monomial basis. -/
namespace NotesR057.D05.U344
open D05.M15.WedgeSign.KernelRank

theorem ideal_monomial_basis : Specs.NotesR057.D05.U344.ideal_monomial_basis := by
  intro K V I _ _ _ _ b S
  classical
  refine ⟨?_, b.ExteriorAlgebra.linearIndependent.comp Subtype.val Subtype.val_injective⟩
  let T : Set (Finset I) := {t | ∃ i ∈ t, i ∈ S}
  let p := coordinateProjection b S
  have hp : (ExteriorAlgebra.map p).toLinearMap = coordinateProjection b.ExteriorAlgebra T := by
    apply b.ExteriorAlgebra.ext
    intro t
    change ExteriorAlgebra.map (coordinateProjection b S) (b.ExteriorAlgebra t) = _
    rw [exterior_map_coordinateProjection, coordinateProjection_basis]
    simp [T]
  intro x
  rw [← coordinateProjection_ker b S, ← map_kernel, TwoSidedIdeal.mem_ker]
  change x ∈ LinearMap.ker (ExteriorAlgebra.map p).toLinearMap ↔
    x ∈ Submodule.span K (b.ExteriorAlgebra '' T)
  rw [hp, coordinateProjection_ker]

end NotesR057.D05.U344
