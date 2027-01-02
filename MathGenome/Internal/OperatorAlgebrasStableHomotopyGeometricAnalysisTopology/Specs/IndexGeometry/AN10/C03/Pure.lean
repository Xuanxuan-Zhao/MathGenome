import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PureNorming
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C03.Pure.Spec
open Star.Spec States.Spec
open scoped InnerProductSpace NNReal
universe u v

def criterion : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Representation A H) (ξ : H)
    (φ : A →L[ℂ] ℂ), IsState A φ → Cyclic A H π ξ →
    (∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) → (IsPureState A φ ↔ Irreducible A H π)

def norming : Prop := PureNorming.Spec.exists_pure_norming_state.{u}

/-- The algebra's universe suffices for the supremum. The bound holds in every universe. -/
def supremum : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A),
    (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : Representation A H), Irreducible A H π → ‖π a‖₊ ≤ ‖a‖₊) ∧
    IsLUB {r : ℝ≥0 | ∃ (H : Type u) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (π : Representation A H),
      Irreducible A H π ∧ r = ‖π a‖₊} ‖a‖₊

end IndexGeometry.AN10.C03.Pure.Spec
