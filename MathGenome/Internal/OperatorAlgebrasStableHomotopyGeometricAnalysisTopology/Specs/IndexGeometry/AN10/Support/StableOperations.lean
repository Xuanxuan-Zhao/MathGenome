import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace IndexGeometry.AN10.StableOperations.Spec
open StableData.Spec Star.Spec
universe u

structure ProjectionLaws (C : Type u) [CStarAlgebra C] where
  equiv : Equivalence (StableEquivalent C)
  monoid : AddCommMonoid (Quot (StableEquivalent C))
  closed : ∀ x y : Projections C, Projection C (blockSum x.2.val y.2.val)
  add : ∀ x y : Projections C, letI := monoid
    Quot.mk (StableEquivalent C) ⟨_, _, closed x y⟩ =
      Quot.mk _ x + Quot.mk _ y
  zero : ∀ (n : ℕ) (h : Projection C (0 : Mat C n)), letI := monoid
    Quot.mk (StableEquivalent C) ⟨n, 0, h⟩ = 0

def projectionMonoid : Prop := ∀ (C : Type u) [CStarAlgebra C], Nonempty (ProjectionLaws C)

def scalarRank : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (L : ProjectionLaws (ForcedUnitization A)), letI := L.monoid
    ∃ r : Quot (StableEquivalent (ForcedUnitization A)) →+ ℕ,
      ∀ x : Projections (ForcedUnitization A),
        r (Quot.mk _ x) = (CStarMatrix.ofMatrix.symm (scalarPart A x.2.val)).rank

structure UnitaryLaws (A : Type u) [NonUnitalCStarAlgebra A] where
  equiv : Equivalence (StableUnitaryPath A)
  group : AddCommGroup (Quot (StableUnitaryPath A))
  closed : ∀ x y : Unitaries A, RelativeUnitary A (blockSum x.2.val y.2.val)
  add : ∀ x y : Unitaries A, letI := group
    Quot.mk (StableUnitaryPath A) ⟨_, _, closed x y⟩ = Quot.mk _ x + Quot.mk _ y
  zero : ∀ (n : ℕ) (h : RelativeUnitary A (1 : AugMat A n)), letI := group
    Quot.mk (StableUnitaryPath A) ⟨n, 1, h⟩ = 0
  adj : ∀ x : Unitaries A, RelativeUnitary A (star x.2.val)
  neg : ∀ x : Unitaries A, letI := group
    Quot.mk (StableUnitaryPath A) ⟨_, _, adj x⟩ = -Quot.mk _ x
  product : ∀ {n} {x y : AugMat A n}, RelativeUnitary A x → RelativeUnitary A y →
    PathIn (RelativeUnitary A) (blockSum (x*y) (1 : AugMat A n)) (blockSum x y)
  exchange : ∀ {n} {x y : AugMat A n}, RelativeUnitary A x → RelativeUnitary A y →
    PathIn (RelativeUnitary A) (blockSum x y) (blockSum y x)
  pad : ∀ (x : Unitaries A) {N} (h : x.1 ≤ N),
    ∃ hy : RelativeUnitary A (identityPad (ForcedUnitization A) h x.2.val),
      StableUnitaryPath A x ⟨N, _, hy⟩

def unitaryGroup : Prop := ∀ (A : Type u) [NonUnitalCStarAlgebra A], Nonempty (UnitaryLaws A)
end IndexGeometry.AN10.StableOperations.Spec
