import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Product
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Insertion
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Laws

/-! R057-D05-365. The two averaged formulas require characteristic zero.
Only the last two clauses require finite dimension. -/
namespace Specs.NotesR057.D05.U365
universe u v

def exteriorCovectors : Prop :=
  D05.M15.ExteriorPairing.AlternatingForms.evaluation.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.elementary.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.shuffle_formula.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.degree_zero.{u,v} ∧
  Product.elementary_alternatization.{u,v} ∧
  Product.tensorForm_alternatization.{u,v} ∧
  Product.multiplication_elementary.{u,v} ∧
  Product.multiplication.{u,v} ∧
  insertion.{u,v} ∧
  insertion_degree_zero.{u,v} ∧
  shuffle_assoc.{u,v} ∧
  shuffle_comm.{u,v} ∧
  shuffle_zero_left.{u,v} ∧
  shuffle_zero_right.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.tensor_normalization.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.product_normalization.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.identification.{u,v} ∧
  D05.M15.ExteriorPairing.AlternatingForms.graded_algebra_equivalence.{u,v}

end Specs.NotesR057.D05.U365
