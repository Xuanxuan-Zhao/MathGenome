import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U344.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Image
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Kernel
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Monomials
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Quotient
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U344.Rank

/-! R057-D05-344. Image, kernel, adapted basis, rank and graded quotient. -/
namespace NotesR057.D05.U344

theorem exteriorMapTheorem : Specs.NotesR057.D05.U344.exteriorMapTheorem := by
  intro K V W _ _ _ _ _ f
  refine ⟨exteriorImage f, exteriorSubtype_injective _,
    fun p => ⟨powerImage f p, powerSubtype_injective _ p⟩,
    map_kernel f, mem_power_kernel_iff f, ?_, ?_, powerZero f⟩
  · intro I _ b S h
    rw [map_kernel f, h]
    exact ideal_monomial_basis b S
  · intro _ p
    exact ⟨(powerRank f p).1, (powerRank f p).2, powerAboveRank f p⟩

theorem gradedExteriorQuotient : Specs.NotesR057.D05.U344.gradedExteriorQuotient := by
  intro K V _ _ _ U
  exact ⟨quotient_map_kernel U, quotientEquiv_projection U,
    quotientEquiv_generator U, quotientEquiv_degree U⟩

end NotesR057.D05.U344
