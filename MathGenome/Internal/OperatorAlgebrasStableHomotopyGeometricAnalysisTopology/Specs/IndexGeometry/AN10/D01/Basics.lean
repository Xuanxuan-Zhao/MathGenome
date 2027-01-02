import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.ProjectionNormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.InvertiblePicture

noncomputable section
namespace IndexGeometry.AN10.D01.Basics.Spec
open StableData.Spec Star.Spec StableOperations.Spec Groups.Spec Algebra
universe u
set_option maxHeartbeats 1200000

def pictures : Prop :=
  ProjectionNormal.Spec.normalForm.{u} ∧ ProjectionNormal.Spec.stableEquality.{u} ∧
  ProjectionNormal.Spec.stableConverse.{u} ∧ InvertiblePicture.Spec.relative.{u} ∧
  InvertiblePicture.Spec.ordinary.{u}

variable (p : projectionMonoid.{u})

abbrev gen {C : Type u} [CStarAlgebra C] {n} {x : Mat C n} (hx : Projection C x) :
    GVWith p C :=
  letI := vMonoidWith p C
  GrothendieckAddGroup.of (Quot.mk (StableEquivalent C) ⟨n,x,hx⟩)

def unital : Prop :=
  ∃ (l : projectionMonoid.{u}) (s : scalarRank.{u}),
  ∀ (C : Type u) [CStarAlgebra C],
    letI := vMonoidWith l C
    letI := vMonoidWith l (ForcedUnitization C)
    ∃ F : GVWith l (ForcedUnitization C) →+ GVWith l C,
      (∀ (n : ℕ) (x : AugMat C n) (hx : Projection (ForcedUnitization C) x),
        ∃ h : Projection C (amplify (fun a : ForcedUnitization C =>
          a.snd + a.fst • (1 : C)) x), F (gen l hx) = gen l h) ∧
      ∃ e : K0With l s C ≃+ GVWith l C, ∀ z, e z = F z.val

def functors : Prop :=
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
  (∀ (A : Type u) [NonUnitalCStarAlgebra A],
    zeroMap (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id _ ∧
    oneMap (NonUnitalStarAlgHom.id ℂ A) = AddMonoidHom.id _
) ∧
  (∀ {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NonUnitalCStarAlgebra C] (f : A →⋆ₙₐ[ℂ] B) (h : B →⋆ₙₐ[ℂ] C),
    zeroMap (h.comp f) = (zeroMap h).comp (zeroMap f) ∧
    oneMap (h.comp f) = (oneMap h).comp (oneMap f)
) ∧
  (∀ {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : unitInterval → A →⋆ₙₐ[ℂ] B), (∀ a, Continuous fun t => f t a) →
    zeroMap (f 0) = zeroMap (f 1) ∧ oneMap (f 0) = oneMap (f 1))
end IndexGeometry.AN10.D01.Basics.Spec
