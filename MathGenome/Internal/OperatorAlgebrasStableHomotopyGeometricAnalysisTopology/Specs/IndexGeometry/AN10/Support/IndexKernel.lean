import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension

noncomputable section
namespace IndexGeometry.AN10.IndexKernel.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
universe u
set_option maxHeartbeats 2000000

def exactness : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ (oneMap : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → K1 A →+ K1 B),
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) {n} {x : AugMat A n} (hx : RelativeUnitary A x),
    ∃ h : RelativeUnitary B (amplify (Unitization.starMap f) x),
      oneMap f (Quot.mk (StableUnitaryPath A) ⟨n,x,hx⟩) =
        Quot.mk (StableUnitaryPath B) ⟨n,_,h⟩
) ∧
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
  ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π),
    (∀ z, d h z = 0 ↔ ∃ a, oneMap π a = z) ∧
    ∀ {n} {x : AugMat B n} (hx : RelativeUnitary B x),
      d h (Quot.mk (StableUnitaryPath B) ⟨n,x,hx⟩) = 0 ↔
        ∃ (k : ℕ) (y : AugMat A (n+k)), RelativeUnitary A y ∧
          amplify (Unitization.starMap π) y = blockSum x (1 : AugMat B k)

end IndexGeometry.AN10.IndexKernel.Spec
