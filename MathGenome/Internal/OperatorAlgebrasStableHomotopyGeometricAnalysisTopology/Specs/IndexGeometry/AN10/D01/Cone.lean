import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SuspendedBoundary
noncomputable section
namespace IndexGeometry.AN10.D01.Cone.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
open ClutchMap.Spec (Frame loopAt cls)
open BottMap.Spec (phase value)
universe u v w
set_option maxHeartbeats 3000000

open SuspendedBoundary.Spec (suspension)
def cone : Prop :=
  ∃ S : suspension.{u,u,u},
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ d : ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B},
    IsExtension i π → K1 B →+ K0With p r I,
  (∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π) {n} {x : AugMat B n} (hx : RelativeUnitary B x),
    (∃ w : AugMat A (n+n), RelativeUnitary A w ∧
      amplify (Unitization.starMap π) w = blockSum x (star x)) ∧
    ∀ w : AugMat A (n+n), RelativeUnitary A w →
      amplify (Unitization.starMap π) w = blockSum x (star x) →
      ∃ (y : AugMat I (n+n)) (hy : Projection (ForcedUnitization I) y)
        (hq : Projection (ForcedUnitization I) (Q (ForcedUnitization I) n)),
        amplify (Unitization.starMap i) y = w * Q (ForcedUnitization A) n * star w ∧
        (d h (Quot.mk (StableUnitaryPath B) ⟨n,x,hx⟩)).val = gen p hy - gen p hq) ∧
  ∃ (β : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r A ≃+ K1 (SA A))
    (σ : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r (SA A) ≃+ K1 A),
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : K0With p r A)
    {n} {x : AugMat A n} (hx : Projection (ForcedUnitization A) x)
    (hP : Projection (ForcedUnitization A) (scalarLift A (scalarPart A x))),
    a.val = gen p hx - gen p hP →
    ∃ (y : AugMat (SA A) n) (hy : RelativeUnitary (SA A) y),
      β A a = Quot.mk (StableUnitaryPath (SA A)) ⟨n,y,hy⟩ ∧
      ∀ t, value y t = phase x t * star (phase (scalarLift A (scalarPart A x)) t)) ∧
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] {n} {x : AugMat (SA A) n}
    (hx : Projection (ForcedUnitization (SA A)) x),
    (∃ w, Frame x w) ∧
    ∀ (z : K0With p r (SA A))
      (hP : Projection (ForcedUnitization (SA A)) (scalarLift (SA A) (scalarPart (SA A) x))),
      z.val = gen p hx - gen p hP → ∀ w, Frame x w →
      ∃ h : RelativeUnitary A (star (w 1) * loopAt x 0 + (1 - loopAt x 0)), σ A z = cls h) ∧
  ∃ δ : ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B},
    IsExtension i π → K0With p r B →+ K1 I,
  (∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π) z, δ h z = σ I (d (S h) (β B z))) ∧
  ∀ (A : Type u) [NonUnitalCStarAlgebra A],
    ∃ h : IsExtension (coneInclusion A) (evOne A),
      (∀ z, δ h z = β A z) ∧ (∀ z, d h z = -((σ A).symm z))

end IndexGeometry.AN10.D01.Cone.Spec
