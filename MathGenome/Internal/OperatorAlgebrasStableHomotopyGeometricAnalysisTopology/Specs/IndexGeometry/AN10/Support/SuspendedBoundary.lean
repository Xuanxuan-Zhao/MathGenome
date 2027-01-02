import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.IndexBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Clutching

noncomputable section
namespace IndexGeometry.AN10.SuspendedBoundary.Spec
open StableData.Spec Star.Spec StableOperations.Spec D01.Groups.Spec D01.Basics.Spec Suspension.Spec
open ClutchMap.Spec (Frame loopAt cls)
open BottMap.Spec (phase value)
universe u v w
set_option maxHeartbeats 3000000

def suspension : Prop :=
  ∀ {I : Type u} {A : Type v} {B : Type w} [NonUnitalCStarAlgebra I]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}, IsExtension i π →
    IsExtension (mapSA i) (mapSA π)

def boundary : Prop :=
  ∃ S : suspension.{u,u,u},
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
  (∀ {I A B I' A' B' : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra I'] [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    {j : I' →⋆ₙₐ[ℂ] A'} {ρ : A' →⋆ₙₐ[ℂ] B'}
    (h : IsExtension i π) (k : IsExtension j ρ)
    (a : I →⋆ₙₐ[ℂ] I') (b : A →⋆ₙₐ[ℂ] A') (c : B →⋆ₙₐ[ℂ] B'),
    b.comp i = j.comp a → c.comp π = ρ.comp b →
    ∀ z, oneMap a (δ h z) = δ k (zeroMap c z)) ∧
  ∀ {I A B : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {i : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (h : IsExtension i π),
    (∀ z, δ h z = σ I (d (S h) (β B z))) ∧
    (∀ z, δ h z = 0 ↔ ∃ x, zeroMap π x = z) ∧
    (∀ z, oneMap i z = 0 ↔ ∃ x, δ h x = z)

end IndexGeometry.AN10.SuspendedBoundary.Spec
