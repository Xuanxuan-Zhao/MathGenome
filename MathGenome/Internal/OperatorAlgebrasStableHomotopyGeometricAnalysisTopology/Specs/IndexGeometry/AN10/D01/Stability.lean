import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.CornerFlip

noncomputable section
namespace IndexGeometry.AN10.D01.Stability.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Basics.Spec
open Compacts.Spec CornerFlip.Spec
universe u
set_option maxHeartbeats 1600000

def stability : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
  ∃ (e : K0With p r A ≃+ K0With p r (B A)) (d : K1 A ≃+ K1 (B A)),
    (∀ (z : K0With p r A) {m n} {x : AugMat A m} {y : AugMat A n}
      (hx : Projection (ForcedUnitization A) x) (hy : Projection (ForcedUnitization A) y),
      z.val = gen p hx - gen p hy →
      ∃ (a : Projection (ForcedUnitization (B A)) (first A x))
        (b : Projection (ForcedUnitization (B A)) (first A y)),
        (e z).val = gen p a - gen p b) ∧
    ∀ {n} {x : AugMat A n} (hx : RelativeUnitary A x),
      ∃ h : RelativeUnitary (B A) (first A x),
        d (Quot.mk (StableUnitaryPath A) ⟨n,x,hx⟩) =
          Quot.mk (StableUnitaryPath (B A)) ⟨n,_,h⟩
end IndexGeometry.AN10.D01.Stability.Spec
