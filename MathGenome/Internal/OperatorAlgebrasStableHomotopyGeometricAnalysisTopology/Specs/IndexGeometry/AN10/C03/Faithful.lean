import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.Gns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.NormingState
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace IndexGeometry.AN10.C03.Faithful.Spec
open IndexGeometry.AN10.Star.Spec States.Spec
open scoped InnerProductSpace
universe u v

def Norming : Prop := NormingState.Spec.exists_norming_state.{u}

def Sum : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    ∃ (H : stateSpace A → Type u) (_ : ∀ i, NormedAddCommGroup (H i))
      (_ : ∀ i, InnerProductSpace ℂ (H i)) (_ : ∀ i, CompleteSpace (H i))
      (π : ∀ i, Representation A (H i)) (ξ : ∀ i, H i)
      (ρ : Representation A (lp H 2)),
      (∀ i, Cyclic A (H i) (π i) (ξ i) ∧ ‖ξ i‖ = 1 ∧
        ∀ a, i.val a = ⟪ξ i, π i a (ξ i)⟫_ℂ) ∧
      (∀ a x i, (ρ a x) i = π i a (x i)) ∧
      Isometry ρ ∧ Nondegenerate A (lp H 2) ρ

def Kernel : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsState A f →
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Representation A H) (ξ : H), Cyclic A H π ξ →
      (∀ a, f a = ⟪ξ, π a ξ⟫_ℂ) →
      (∀ a, π a = 0 ↔ ∀ b, f (star b * star a * a * b) = 0) ∧
      (IsFaithful A f → Function.Injective π)

end IndexGeometry.AN10.C03.Faithful.Spec
