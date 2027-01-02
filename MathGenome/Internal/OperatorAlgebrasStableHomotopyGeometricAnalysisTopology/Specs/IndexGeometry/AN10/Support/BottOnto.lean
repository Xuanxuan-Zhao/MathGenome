import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottMap

noncomputable section
namespace IndexGeometry.AN10.BottOnto.Spec
open StableData.Spec Star.Spec Suspension.Spec StableOperations.Spec D01.Groups.Spec
open D01.Basics.Spec (gen)
open BottMap.Spec (phase value)
universe u

/-- Surjectivity for any realization of the intrinsic unital Bott formula. -/
def onto : Prop :=
  ∀ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∀ (C : Type u) [CStarAlgebra C] (β : K0With p r C →+ K1 (SA C))
    (e : GVWith p C ≃+ K0With p r C),
    (∀ {n} {x : Mat C n} (hx : Projection C x),
      ∃ (y : AugMat (SA C) n) (hy : RelativeUnitary (SA C) y),
        β (e (gen p hx)) = Quot.mk (StableUnitaryPath (SA C)) ⟨n,y,hy⟩ ∧
        ∀ t, amplify (fun a : ForcedUnitization C => a.snd + a.fst • (1 : C))
          (value y t) = phase x t) →
    Function.Surjective β

end IndexGeometry.AN10.BottOnto.Spec
