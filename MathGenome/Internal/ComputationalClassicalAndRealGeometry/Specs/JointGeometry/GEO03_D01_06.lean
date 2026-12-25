import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SpreadAffine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_02_Complete
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PlaneOrder

namespace JointGeometry.GraphSpreadCompletionSpec

universe u v

/-- The graph incidence is affine, and the incidence obtained by adjoining
its parallel classes and the line at infinity is a finite projective plane
of order `q`. -/
def graphSpreadCompletion : Prop :=
  ∀ {K : Type u} [Field K] {W : Type v} [AddCommGroup W] [Module K W]
    (M : Set (W →ₗ[K] W)) [Finite W] (q : ℕ),
    2 ≤ q → Nat.card W = q → Nat.card M = q →
    GraphSpread.InvertibleDifferences M →
    ∃ A : AffinePlane.{v, v},
      A.toIncidenceStructure = GraphSpreadSpec.incidenceValue K W M ∧
      ∃ P : ProjectivePlane.{v, v},
        P.toIncidenceStructure = CompletionSpec.incidenceValue A ∧
        ∃ hP : Finite P.Point,
          Finite P.Line ∧ @PlaneOrderSpec.hasOrderValue P hP q

end JointGeometry.GraphSpreadCompletionSpec
