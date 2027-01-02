import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FiniteCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData

noncomputable section
namespace IndexGeometry.AN10.CornerApproximation.Spec
open StableData.Spec Compacts.Spec
universe u

variable (A : Type u) [NonUnitalCStarAlgebra A] {n : ℕ}

def InCorner (m : ℕ) (x : AugMat (B A) n) : Prop :=
  ∀ i j, (x i j).snd.val ∈ Set.range (finiteCorner A m)

def Approx (R : AugMat (B A) n → Prop) : Prop :=
  (∀ x, R x → ∃ m, 0 < m ∧ ∃ y, InCorner A m y ∧ PathIn R x y) ∧
  (∀ (f : unitInterval → AugMat (B A) n), Continuous f → (∀ t, R (f t)) →
    ∀ a b, InCorner A a (f 0) → InCorner A b (f 1) →
    ∃ m, 0 < m ∧ ∃ H : unitInterval × unitInterval → AugMat (B A) n,
      Continuous H ∧ (∀ s t, R (H (s,t))) ∧
      (∀ t, H (0,t) = f t) ∧ (∀ t, InCorner A m (H (1,t))) ∧
      ∀ s, H (s,0) = f 0 ∧ H (s,1) = f 1)

def InvertiblesApprox : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ),
    Approx A (n := n) (RelativeInvertible (B A))

def ProjectionsApprox : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n : ℕ) (P : Mat ℂ n),
    Approx A (n := n) (fun x => Projection _ x ∧ scalarPart (B A) x = P)
end IndexGeometry.AN10.CornerApproximation.Spec
