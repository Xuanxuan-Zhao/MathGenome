import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottMap

noncomputable section
namespace IndexGeometry.AN10.BottInjective
open StableData.Spec Star.Spec Suspension.Spec StableOperations.Spec D01.Groups.Spec
open D01.Basics.Spec (gen)
open BottMap.Spec (phase value)
universe u
set_option maxHeartbeats 1500000

/-- The intrinsic unital Bott homomorphism is injective, for any choice
of suspended representatives with the prescribed first coordinate. -/
def Expected : Prop :=
  ∀ (p : projectionMonoid.{u}) (g : unitaryGroup.{u}) (C : Type u) [CStarAlgebra C],
    letI := vMonoidWith p C
    letI := k1GroupWith g (SA C)
    ∀ β : GVWith p C →+ K1 (SA C),
      (∀ {n} {x : Mat C n} (hx : Projection C x),
        ∃ (y : AugMat (SA C) n) (hy : RelativeUnitary (SA C) y),
          β (gen p hx) = Quot.mk (StableUnitaryPath (SA C)) ⟨n,y,hy⟩ ∧
          ∀ t, amplify (fun a : ForcedUnitization C => a.snd + a.fst • (1 : C))
            (value y t) = phase x t) →
      Function.Injective β

end IndexGeometry.AN10.BottInjective
