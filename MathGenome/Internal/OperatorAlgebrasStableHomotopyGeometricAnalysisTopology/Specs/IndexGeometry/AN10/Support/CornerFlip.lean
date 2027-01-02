import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FiniteCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics

noncomputable section
namespace IndexGeometry.AN10.CornerFlip.Spec
open StableData.Spec Compacts.Spec Star.Spec D01.Basics.Spec D01.Groups.Spec
open scoped CStarAlgebra
universe u
set_option maxHeartbeats 1200000
variable (A : Type u) [NonUnitalCStarAlgebra A] {n m : ℕ}

abbrev first (Y : AugMat A n) : AugMat (B A) n :=
  amplify (fun z : ForcedUnitization A =>
    (⟨z.fst,corner A z.snd⟩ : ForcedUnitization (B A))) Y

/-- A finite representative and its flattening with the same block entries. -/
def flattening (X : AugMat (B A) n) (Y : AugMat A (n*m)) : Prop :=
  ∀ i j, ∃ x : Matrix (Fin m) (Fin m) A,
    (X i j).snd.val = finiteCorner A m x ∧ ∀ a b : Fin m,
      Y (finProdFinEquiv (i,a)) (finProdFinEquiv (j,b)) =
        (Unitization.inl (if a = b then (X i j).fst else 0) : ForcedUnitization A) +
        (Unitization.inr (x a b) : ForcedUnitization A)

def projection : Prop :=
  ∀ (p : StableOperations.Spec.projectionMonoid.{u}) (A : Type u) [NonUnitalCStarAlgebra A]
    (n m : ℕ), 0 < m → ∀ (X : AugMat (B A) n) (Y : AugMat A (n*m)),
    flattening A X Y → ∀ h : Projection (ForcedUnitization (B A)) X,
    letI := vMonoidWith p (ForcedUnitization (B A))
    Projection (ForcedUnitization A) Y ∧
    ∃ (s : Projection (ForcedUnitization (B A)) (scalarLift (B A) (scalarPart (B A) X)))
      (k : Projection (ForcedUnitization (B A)) (first A Y))
      (l : Projection (ForcedUnitization (B A)) (first A (scalarLift A (scalarPart A Y)))),
      gen p h - gen p s = gen p k - gen p l

def invertible : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (n m : ℕ), 0 < m →
    ∀ (X : AugMat (B A) n) (Y : AugMat A (n*m)),
    flattening A X Y → RelativeInvertible (B A) X →
    RelativeInvertible A Y ∧ RelativeInvertible (B A) (first A Y) ∧
    InvertiblePicture.Spec.Stable (RelativeInvertible (B A)) X (first A Y)
end IndexGeometry.AN10.CornerFlip.Spec
