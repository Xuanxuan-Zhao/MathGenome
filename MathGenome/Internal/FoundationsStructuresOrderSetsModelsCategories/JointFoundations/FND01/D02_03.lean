import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.D02_02
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace JointFoundations.FND01.D02_03

/-- Mathlib constructs the supremum in the rational Cauchy quotient directly. -/
theorem has_suprema : HasSuprema ℝ :=
  fun _ hne hb => Real.exists_isLUB hne hb

/-- Apply the supremum-to-convergence direction of D02-01 to this quotient. -/
theorem cauchy_complete (x : ℕ → ℝ) (hx : FieldCauchy x) :
    ∃ a : ℝ, FieldConverges x a :=
  (D02_01.cauchyCompleteIffHasSuprema CauchyClasses.archimedean_field.2).mpr
    has_suprema x hx

end JointFoundations.FND01.D02_03
