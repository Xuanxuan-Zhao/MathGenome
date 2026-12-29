import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U365.Product
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U365.Insertion
import MathGenome.Internal.NotesSupplements057.NotesR057.D05.U365.Laws

namespace NotesR057.D05.U365

/-- R057-D05-365. Exterior covectors, shuffle multiplication and first-slot insertion. -/
theorem exteriorCovectors : Specs.NotesR057.D05.U365.exteriorCovectors :=
  ⟨D05.M15.ExteriorPairing.AlternatingForms.evaluation,
   D05.M15.ExteriorPairing.AlternatingForms.elementary,
   D05.M15.ExteriorPairing.AlternatingForms.shuffle_formula,
   D05.M15.ExteriorPairing.AlternatingForms.degree_zero,
   Product.elementary_alternatization,
   Product.tensorForm_alternatization,
   Product.multiplication_elementary,
   Product.multiplication,
   insertion,
   insertion_degree_zero,
   shuffle_assoc,
   shuffle_comm,
   shuffle_zero_left,
   shuffle_zero_right,
   D05.M15.ExteriorPairing.AlternatingForms.tensor_normalization,
   D05.M15.ExteriorPairing.AlternatingForms.product_normalization,
   D05.M15.ExteriorPairing.AlternatingForms.identification,
   D05.M15.ExteriorPairing.AlternatingForms.graded_algebra_equivalence⟩

end NotesR057.D05.U365
