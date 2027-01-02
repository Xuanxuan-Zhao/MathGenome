import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension

noncomputable section
namespace IndexGeometry.AN10.D01.DefectIndex.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
universe u
set_option maxHeartbeats 2000000

def defectIndex : Prop :=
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
  ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π) {n} {x : AugMat B n} (hx : RelativeUnitary B x)
    (v : AugMat A n), PartialIsometry (ForcedUnitization A) v →
    amplify (Unitization.starMap π) v = x →
    ∃ (k c : AugMat I n) (hk : Projection (ForcedUnitization I) k)
      (hc : Projection (ForcedUnitization I) c),
      scalarPart I k = 0 ∧ scalarPart I c = 0 ∧
      amplify (Unitization.starMap i) k = 1 - star v * v ∧
      amplify (Unitization.starMap i) c = 1 - v * star v ∧
      (d h (Quot.mk (StableUnitaryPath B) ⟨n,x,hx⟩)).val = gen p hk - gen p hc

end IndexGeometry.AN10.D01.DefectIndex.Spec
