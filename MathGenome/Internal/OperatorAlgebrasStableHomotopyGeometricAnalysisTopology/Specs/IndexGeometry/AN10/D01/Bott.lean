import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BottMap

noncomputable section
namespace IndexGeometry.AN10.D01.Bott.Spec
open StableData.Spec Star.Spec Suspension.Spec StableOperations.Spec Groups.Spec
open Basics.Spec (gen)
open BottMap.Spec (value phase)
universe u
set_option maxHeartbeats 1500000

def periodicity : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ (zeroMap : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → K0With p r A →+ K0With p r B)
    (oneMap : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → K1 A →+ K1 B),
  ∃ (β : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r A ≃+ K1 (SA A))
    (E₀ : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r (SA (SA A)) ≃+ K0With p r A)
    (E₁ : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K1 (SA (SA A)) ≃+ K1 A),
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (z : K0With p r A) {m n} {x : AugMat A m} {y : AugMat A n}
    (hx : Projection (ForcedUnitization A) x) (hy : Projection (ForcedUnitization A) y),
    z.val = gen p hx - gen p hy →
    ∃ (a : Projection (ForcedUnitization B) (amplify (Unitization.starMap f) x))
      (b : Projection (ForcedUnitization B) (amplify (Unitization.starMap f) y)),
      (zeroMap f z).val = gen p a - gen p b
) ∧
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) {n} {x : AugMat A n} (hx : RelativeUnitary A x),
    ∃ h : RelativeUnitary B (amplify (Unitization.starMap f) x),
      oneMap f (Quot.mk (StableUnitaryPath A) ⟨n,x,hx⟩) =
        Quot.mk (StableUnitaryPath B) ⟨n,_,h⟩
) ∧
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : K0With p r A)
    {n} {x : AugMat A n} (hx : Projection (ForcedUnitization A) x)
    (hP : Projection (ForcedUnitization A) (scalarLift A (scalarPart A x))),
    a.val = gen p hx - gen p hP →
    ∃ (y : AugMat (SA A) n) (hy : RelativeUnitary (SA A) y),
      β A a = Quot.mk (StableUnitaryPath (SA A)) ⟨n,y,hy⟩ ∧
      ∀ t, value y t = phase x t * star (phase (scalarLift A (scalarPart A x)) t)) ∧
  ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B),
    (∀ a, β B (zeroMap f a) = oneMap (mapSA f) (β A a)) ∧
    (∀ a, E₀ B (zeroMap (mapSA (mapSA f)) a) = zeroMap f (E₀ A a)) ∧
    (∀ a, E₁ B (oneMap (mapSA (mapSA f)) a) = oneMap f (E₁ A a))

end IndexGeometry.AN10.D01.Bott.Spec
