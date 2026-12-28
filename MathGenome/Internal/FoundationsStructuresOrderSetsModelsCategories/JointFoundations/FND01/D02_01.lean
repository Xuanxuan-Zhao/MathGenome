import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.TailBounds
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.Bisection

namespace JointFoundations.FND01.D02_01

/-- In an Archimedean ordered field, Cauchy completeness is equivalent
to the least-upper-bound property (FND01-D02-01). -/
theorem cauchyCompleteIffHasSuprema {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (harch : NaturalsUnbounded F) :
    (∀ x : ℕ → F, FieldCauchy x → ∃ a : F, FieldConverges x a) ↔ HasSuprema F := by
  constructor
  · intro complete S hne hb
    obtain ⟨a, _, _, _, _, _, _, _, _, ha, _, hlimit⟩ :=
      Bisection.exists_intervals harch S hne hb
    obtain ⟨x, hx⟩ := complete a ha
    exact ⟨x, (hlimit x hx).2⟩
  · exact TailBounds.cauchyConvergenceOfSuprema harch

end JointFoundations.FND01.D02_01
