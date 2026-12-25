import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_BlockNormalization

noncomputable section

open scoped TensorProduct

namespace JointGeometry.MOCoalgebra.Specs.Expected

open EMSpaces.Specs (F₂)

def blockCoalgebraLaws : Prop :=
  ∀ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts) (β : BlockStages W r)
    (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q),
    NormalizedDiagonal r e β Δ →
    InStableRange r e →
    (∀ x : Grade W 0, ∃ t : F₂, x = t • W.u) →
    ∃ (C : Coalgebra F₂ (Total W)) (v : Reduced (T 0 0) 0 ≃ₗ[F₂] F₂),
      IsRankZeroEvaluation v ∧
      (∀ q x, C.comul (incl W q x) = inclTensor W q (Δ q x)) ∧
      (∀ x, C.counit (incl W 0 x) = v (r.r 0 0 0 x)) ∧
      (∀ q x, C.counit (incl W (q + 1) x) = 0) ∧
      C.counit (incl W 0 W.u) = 1 ∧
      C.comul (incl W 0 W.u) = incl W 0 W.u ⊗ₜ[F₂] incl W 0 W.u

end JointGeometry.MOCoalgebra.Specs.Expected
