import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ClutchMap
noncomputable section
namespace IndexGeometry.AN10.D01.Clutching.Spec
open ClutchMap.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
universe u
set_option maxHeartbeats 1200000

def clutching : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ σ : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r (SA A) ≃+ K1 A,
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] {n} {x : AugMat (SA A) n}
    (hx : Projection (ForcedUnitization (SA A)) x),
    (∃ w, Frame x w) ∧
    ∀ (z : K0With p r (SA A))
      (hP : Projection (ForcedUnitization (SA A)) (scalarLift (SA A) (scalarPart (SA A) x))),
      z.val = gen p hx - gen p hP → ∀ w, Frame x w →
      ∃ h : RelativeUnitary A (star (w 1) * loopAt x 0 + (1 - loopAt x 0)), σ A z = cls h) ∧
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] {i j} {x : AugMat (SA A) (i+j)}
    (hx : Projection (ForcedUnitization (SA A)) x)
    (z : K0With p r (SA A))
    (hP : Projection (ForcedUnitization (SA A)) (scalarLift (SA A) (scalarPart (SA A) x))),
    z.val = gen p hx - gen p hP → loopAt x 0 = blockSum (1 : AugMat A i) (0 : AugMat A j) →
    ∀ w, Frame x w → (∃ (a : AugMat A i) (b : AugMat A j), w 1 = blockSum a b) ∧
    ∀ (a : AugMat A i) (b : AugMat A j), w 1 = blockSum a b →
      ∃ h : RelativeUnitary A (star a), σ A z = cls h) ∧
  ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (f : A →⋆ₙₐ[ℂ] B),
    ∃ (F : K0With p r (SA A) →+ K0With p r (SA B)) (G : K1 A →+ K1 B),
    (∀ (z : K0With p r (SA A)) {m n} {x : AugMat (SA A) m} {y : AugMat (SA A) n}
      (hx : Projection (ForcedUnitization (SA A)) x) (hy : Projection (ForcedUnitization (SA A)) y),
      z.val = gen p hx - gen p hy →
      ∃ (a : Projection (ForcedUnitization (SA B)) (amplify (Unitization.starMap (mapSA f)) x))
        (b : Projection (ForcedUnitization (SA B)) (amplify (Unitization.starMap (mapSA f)) y)),
        (F z).val = gen p a - gen p b) ∧
    (∀ {n} {x : AugMat A n} (hx : RelativeUnitary A x),
      ∃ h : RelativeUnitary B (amplify (Unitization.starMap f) x), G (cls hx) = cls h) ∧
    ∀ z, σ B (F z) = G (σ A z)
end IndexGeometry.AN10.D01.Clutching.Spec
