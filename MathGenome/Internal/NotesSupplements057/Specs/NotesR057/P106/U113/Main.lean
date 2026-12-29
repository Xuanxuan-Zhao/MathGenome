import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.DirectionalQuotients
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.Subgradients

open VariationalNotes.ConvexAnalysis.Specs
universe u

/-- R057-P1-06-113. Directional support in the continuous dual. -/
def Specs.NotesR057.P106.U113.directionalSupport : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    (f : X → WithTop ℝ), Proper f → IsConvex f → ∀ x : X, f x < ⊤ →
    subdifferential f x =
      {y : X →L[ℝ] ℝ | ∀ d : X, (y d : EReal) ≤ directionalDerivative f x d}
