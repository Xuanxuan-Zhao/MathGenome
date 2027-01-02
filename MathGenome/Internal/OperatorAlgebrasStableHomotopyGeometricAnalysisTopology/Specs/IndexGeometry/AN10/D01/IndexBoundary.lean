import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Basics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Suspension

noncomputable section
namespace IndexGeometry.AN10.D01.IndexBoundary.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
universe u
set_option maxHeartbeats 2000000

def exactSegment : Prop :=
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
  (∀ {I A B I' A' B' : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra I'] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    {j : I' →⋆ₙₐ[ℂ] A'} {ρ : A' →⋆ₙₐ[ℂ] B'}
    (h : IsExtension i π) (k : IsExtension j ρ)
    (a : I →⋆ₙₐ[ℂ] I') (b : A →⋆ₙₐ[ℂ] A') (c : B →⋆ₙₐ[ℂ] B'),
    b.comp i = j.comp a → c.comp π = ρ.comp b →
    ∀ z, zeroMap a (d h z) = d k (oneMap c z)) ∧
  ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π),
    (∀ z, oneMap π z = 0 ↔ ∃ x, oneMap i x = z) ∧
    (∀ z, d h z = 0 ↔ ∃ x, oneMap π x = z) ∧
    (∀ z, zeroMap i z = 0 ↔ ∃ x, d h x = z) ∧
    (∀ z, zeroMap π z = 0 ↔ ∃ x, zeroMap i x = z)

end IndexGeometry.AN10.D01.IndexBoundary.Spec
