import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Groups

noncomputable section
namespace IndexGeometry.AN10.ProjectionNormal.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec Algebra
universe u

variable (p : projectionMonoid.{u}) (A : Type u) [NonUnitalCStarAlgebra A]

abbrev cls (x : Projections (ForcedUnitization A)) : GVWith p (ForcedUnitization A) :=
  letI := vMonoidWith p (ForcedUnitization A)
  GrothendieckAddGroup.of (Quot.mk (StableEquivalent (ForcedUnitization A)) x)

def normalForm : Prop :=
  ∀ (l : projectionMonoid.{u}) (r : scalarRank.{u})
    (D : Type u) [NonUnitalCStarAlgebra D],
    letI := vMonoidWith l (ForcedUnitization D)
    ∀ z : K0With l r D, ∃ (n : ℕ) (x : AugMat D n)
      (hx : Projection (ForcedUnitization D) x)
      (hs : Projection (ForcedUnitization D) (scalarLift D (scalarPart D x))),
      z.val = cls l D ⟨n,x,hx⟩ - cls l D ⟨n,_,hs⟩

def stableEquality : Prop :=
  ∀ (l : projectionMonoid.{u}) (D : Type u) [NonUnitalCStarAlgebra D],
    letI := vMonoidWith l (ForcedUnitization D)
    ∀ (n : ℕ) (x y : AugMat D n)
      (hx : Projection (ForcedUnitization D) x) (hy : Projection (ForcedUnitization D) y),
      scalarPart D x = scalarPart D y →
      (cls l D ⟨n,x,hx⟩ = cls l D ⟨n,y,hy⟩ ↔
        ∃ (k N : ℕ) (h : n+k ≤ N),
          let pad := fun a : AugMat D n =>
            zeroPad (ForcedUnitization D) h (blockSum a (1 : AugMat D k))
          PathIn (fun b => Projection (ForcedUnitization D) b ∧
            scalarPart D b = scalarPart D (pad x)) (pad x) (pad y))

def stableConverse : Prop :=
  ∀ (l : projectionMonoid.{u}) (D : Type u) [NonUnitalCStarAlgebra D],
    letI := vMonoidWith l (ForcedUnitization D)
    ∀ (n : ℕ) (x y : AugMat D n)
      (hx : Projection (ForcedUnitization D) x) (hy : Projection (ForcedUnitization D) y)
      (k N : ℕ) (h : n+k ≤ N),
      PathIn (Projection (ForcedUnitization D))
        (zeroPad (ForcedUnitization D) h (blockSum x (1 : AugMat D k)))
        (zeroPad (ForcedUnitization D) h (blockSum y (1 : AugMat D k))) →
      cls l D ⟨n,x,hx⟩ = cls l D ⟨n,y,hy⟩

end IndexGeometry.AN10.ProjectionNormal.Spec
