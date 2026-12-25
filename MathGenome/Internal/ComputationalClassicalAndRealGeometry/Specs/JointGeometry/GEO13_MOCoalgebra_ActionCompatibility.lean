import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_BlockNormalization

open scoped TensorProduct

namespace JointGeometry.MOCoalgebra.Specs.Expected

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)

/-- The normalized diagonal intertwines the stable operation action with the
action through the operation coproduct. -/
def blockCompatibleAction : Prop :=
  ∀ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q)
    (δ : Total W →ₗ[F₂] Total W ⊗[F₂] Total W),
    NormalizedDiagonal r e β Δ →
    InStableRange r e →
    (∀ q x, δ (incl W q x) = inclTensor W q (Δ q x)) →
    ∀ (O : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
      (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
      Coherent O → IsAlexanderWhitney (O 0) → Laws O A R U → CompatibleAction W δ A

end JointGeometry.MOCoalgebra.Specs.Expected
