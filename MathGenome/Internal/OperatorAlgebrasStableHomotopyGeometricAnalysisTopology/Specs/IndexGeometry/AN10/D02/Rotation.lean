import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.RotationTrace

namespace IndexGeometry.AN10.Rotation.Spec
open Covariance.Spec FullNorm.Spec
universe u v

def irrationalRotation : Prop :=
  presentation.{u,v} ∧ rotationTrace.{u} ∧
  ∀ θ : ℝ, Irrational θ →
    ∀ (α : System A G) (h : Haar.Spec.LeftHaar counting), Rotates (phase θ) α →
    ∀ {B : Type u} [CStarAlgebra B] (j : D →ₗ[ℂ] B), IsFull α counting h j →
      Nontrivial B ∧ ∀ I : Star.Spec.ClosedTwoSidedIdeal B,
        I.toSubmodule ≠ ⊥ → I.toSubmodule = ⊤
end IndexGeometry.AN10.Rotation.Spec
