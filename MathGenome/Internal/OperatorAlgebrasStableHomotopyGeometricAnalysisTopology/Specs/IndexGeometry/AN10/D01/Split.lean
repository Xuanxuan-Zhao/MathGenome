import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension

noncomputable section
namespace IndexGeometry.AN10.D01.Split.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Algebra Basics.Spec
universe u
set_option maxHeartbeats 1200000

def splitExact {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (i : X →+ Y) (q : Y →+ Z) (s : Z →+ Y) : Prop :=
  Function.Injective i ∧ (∀ y, q y = 0 ↔ ∃ x, i x = y) ∧
    Function.Surjective q ∧ Function.RightInverse s q

def splitAdditivity : Prop :=
  ∃ (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u}),
  letI : ∀ (C : Type u) [CStarAlgebra C], AddCommMonoid (V C) := vMonoidWith p
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ (zeroMap : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → K0With p r A →+ K0With p r B)
    (oneMap : ∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B],
    (A →⋆ₙₐ[ℂ] B) → K1 A →+ K1 B),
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
  ∀ {J A B : Type u} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (i : J →⋆ₙₐ[ℂ] A) (q : A →⋆ₙₐ[ℂ] B) (s : B →⋆ₙₐ[ℂ] A),
    Suspension.Spec.IsExtension i q → Function.RightInverse s q →
    splitExact (zeroMap i) (zeroMap q) (zeroMap s) ∧
    splitExact (oneMap i) (oneMap q) (oneMap s)
end IndexGeometry.AN10.D01.Split.Spec
