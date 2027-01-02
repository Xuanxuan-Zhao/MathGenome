import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SuspendedMatrices

noncomputable section
namespace IndexGeometry.AN10.BottMap.Spec
open StableData.Spec Star.Spec Suspension.Spec StableOperations.Spec D01.Groups.Spec
open D01.Basics.Spec (gen)
universe u
set_option maxHeartbeats 1500000

abbrev circle : C(unitInterval, ℂ) := z

def phase {C : Type u} [CStarAlgebra C] {n} (x : Mat C n) (t : unitInterval) :=
  (1 - x) + circle t • x

def value {A : Type u} [NonUnitalCStarAlgebra A] {n}
    (x : AugMat (SA A) n) (t : unitInterval) : AugMat A n :=
  amplify (fun a : ForcedUnitization (SA A) =>
    (⟨a.fst, a.snd.val t⟩ : ForcedUnitization A)) x

def bott : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ β : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r A →+ K1 (SA A),
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : K0With p r A)
    {n} {x : AugMat A n} (hx : Projection (ForcedUnitization A) x)
    (hP : Projection (ForcedUnitization A) (scalarLift A (scalarPart A x))),
    a.val = gen p hx - gen p hP →
    ∃ (y : AugMat (SA A) n) (hy : RelativeUnitary (SA A) y),
      β A a = Quot.mk (StableUnitaryPath (SA A)) ⟨n,y,hy⟩ ∧
      ∀ t, value y t = phase x t * star (phase (scalarLift A (scalarPart A x)) t)) ∧
  (∀ (C : Type u) [CStarAlgebra C], ∃ e : GVWith p C ≃+ K0With p r C,
    ∀ {n} {x : Mat C n} (hx : Projection C x),
    (∃ h : Projection (ForcedUnitization C) (amplify (inclusion C) x),
      (e (gen p hx)).val = gen p h) ∧
    ∃ (y : AugMat (SA C) n) (hy : RelativeUnitary (SA C) y),
      β C (e (gen p hx)) = Quot.mk (StableUnitaryPath (SA C)) ⟨n,y,hy⟩ ∧
      ∀ t, amplify (fun a : ForcedUnitization C => a.snd + a.fst • (1 : C))
        (value y t) = phase x t) ∧
  ∀ {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : A →⋆ₙₐ[ℂ] D),
    ∃ (k : K0With p r A →+ K0With p r D) (l : K1 (SA A) →+ K1 (SA D)),
    (∀ (a : K0With p r A) {m n} {x : AugMat A m} {y : AugMat A n}
      (hx : Projection (ForcedUnitization A) x) (hy : Projection (ForcedUnitization A) y),
      a.val = gen p hx - gen p hy →
      ∃ (b : Projection (ForcedUnitization D) (amplify (Unitization.starMap f) x))
        (c : Projection (ForcedUnitization D) (amplify (Unitization.starMap f) y)),
        (k a).val = gen p b - gen p c) ∧
    (∀ {n} {y : AugMat (SA A) n} (hy : RelativeUnitary (SA A) y),
      ∃ h : RelativeUnitary (SA D) (amplify (Unitization.starMap (mapSA f)) y),
        l (Quot.mk (StableUnitaryPath (SA A)) ⟨n,y,hy⟩) =
          Quot.mk (StableUnitaryPath (SA D)) ⟨n,_,h⟩) ∧
    ∀ a, β D (k a) = l (β A a)
end IndexGeometry.AN10.BottMap.Spec
