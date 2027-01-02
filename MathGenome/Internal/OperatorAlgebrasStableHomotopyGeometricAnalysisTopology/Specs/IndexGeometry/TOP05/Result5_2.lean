import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProjectionK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PointCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D01.Clutching

noncomputable section
namespace IndexGeometry.TOP05.Operator
open JointGeometry.Spectra.Specs AN10 AN10.Star.Spec AN10.StableData.Spec
open AN10.D01.Groups.Spec AN10.D01.Basics.Spec AN10.Suspension.Spec
open AN10.StableOperations.Spec AN10.ClutchMap.Spec
open ProjectionK BundleKSpec
open scoped unitInterval ZeroAtInfty OnePoint
universe u
set_option maxHeartbeats 2000000

structure Chart (B : BasedSpace.{u}) (A : Type u) [NonUnitalCStarAlgebra A] where
  compact : CompactSpace B
  haus : T2Space B
  unit : ForcedUnitization A ≃⋆ₐ[ℂ] C(B,ℂ)
  aug : ∀ z, unit z B.point = augmentation A z

structure Model (B : BasedSpace.{u}) (A : Type u) [NonUnitalCStarAlgebra A] where
  base : Chart B A
  susp : Chart (suspension B) (SA A)
  coord : ∀ z t x, susp.unit z (suspMk B t x) = base.unit (Unitization.starMap (evaluate t) z) x

def pairModels : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : Set X) (h : IsClosed D),
  letI : LocallyCompactSpace ↥(Dᶜ) := h.isOpen_compl.locallyCompactSpace
  ∃ (m : Model (pairSpace D h) C₀(↥(Dᶜ),ℂ)) (q : C(X,pairSpace D h)),
    (∃ j : pairSpace D h ≃ₜ OnePoint ↥(Dᶜ), j (pairSpace D h).point = ∞ ∧
      ∀ x : ↥(Dᶜ), j (q x.val) = ↑x) ∧
    (∀ x ∈ D, q x = (pairSpace D h).point) ∧
    ∀ f (x : ↥(Dᶜ)), m.base.unit (inclusion _ f) (q x.val) = f x

variable (p : projectionMonoid.{u}) (r : scalarRank.{u}) (g : unitaryGroup.{u})

def SendsZero {A D : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]
    (f : A →⋆ₙₐ[ℂ] D) (F : K0With p r A →+ K0With p r D) : Prop :=
  ∀ (z : K0With p r A) {i j} {x : AugMat A i} {y : AugMat A j}
    (hx : Projection (ForcedUnitization A) x) (hy : Projection (ForcedUnitization A) y),
    z.val = gen p hx - gen p hy →
    ∃ (a : Projection (ForcedUnitization D) (amplify (Unitization.starMap f) x))
      (b : Projection (ForcedUnitization D) (amplify (Unitization.starMap f) y)),
      (F z).val = gen p a - gen p b

def absolute : Prop :=
  ∃ e : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    K0 X ≃+ K0With p r C(X,ℂ),
  (∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : PlaneBundle ℂ X} {a : Rep X}, Represents E a →
    ∃ h : Projection (ForcedUnitization C(X,ℂ)) (amplify (inclusion C(X,ℂ)) a.2.val),
      (e X (ofBundle E)).val = gen p h) ∧
  ∀ {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y,X)),
    ∃ (φ : C(X,ℂ) →⋆ₙₐ[ℂ] C(Y,ℂ)) (F : K0With p r C(X,ℂ) →+ K0With p r C(Y,ℂ))
      (P : K0 X →+ K0 Y), (∀ a, φ a = a.comp f) ∧ SendsZero p r φ F ∧
      BundleGroup.Pulls f P ∧ ∀ z, e Y (P z) = F (e X z)

def restriction {B : BasedSpace.{u}} {A : Type u} [NonUnitalCStarAlgebra A]
    (c : Chart B A) (e : reduced ℂ B ≃+ K0With p r A) : Prop :=
  letI := vMonoidWith p (ForcedUnitization A)
  letI := c.compact
  letI := c.haus
  ∃ E : K0 B ≃+ GVWith p (ForcedUnitization A),
    (∀ {D : PlaneBundle ℂ B} {a : Rep B}, Represents D a →
      ∃ h : Projection (ForcedUnitization A) (amplify c.unit.symm a.2.val),
        E (ofBundle D) = gen p h) ∧
    (∀ z, epsilonStarWith p r A (E z) = rankAt ℂ B.point z) ∧
    ∀ z, (e z).val = E z.val

def pullsReduced {B D : BasedSpace.{u}} (f : BasedMap D B)
    (P : reduced ℂ B →+ reduced ℂ D) : Prop :=
  ∃ H : BundleKSpec.Group ℂ B →+ BundleKSpec.Group ℂ D,
    (∀ E, H (ofBundle E) = ofBundle (E.pullback f.hom)) ∧ ∀ z, (P z).val = H z.val

def comparison : Prop :=
  letI : ∀ (A : Type u) [NonUnitalCStarAlgebra A], AddCommGroup (K1 A) := k1GroupWith g
  ∃ (e : ∀ {B : BasedSpace.{u}} {A : Type u} [NonUnitalCStarAlgebra A],
    Chart B A → reduced ℂ B ≃+ K0With p r A)
    (clutch : ∀ (A : Type u) [NonUnitalCStarAlgebra A], K0With p r (SA A) ≃+ K1 A),
  (∀ {B : BasedSpace.{u}} {A : Type u} [NonUnitalCStarAlgebra A] (c : Chart B A),
    restriction p r c (e c)) ∧
  (∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] (D : Set X) (h : IsClosed D),
    letI : LocallyCompactSpace ↥(Dᶜ) := h.isOpen_compl.locallyCompactSpace
    ∃ (m : Model (pairSpace D h) C₀(↥(Dᶜ),ℂ))
      (even : relative ℂ D h ≃+ K0With p r C₀(↥(Dᶜ),ℂ))
      (odd : negative ℂ 1 D h ≃+ K1 C₀(↥(Dᶜ),ℂ)),
      even = e m.base ∧ odd = (e m.susp).trans (clutch _)) ∧
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] {i} {x : AugMat (SA A) i}
    (hx : Projection (ForcedUnitization (SA A)) x),
    (∃ w, Frame x w) ∧
    ∀ (z : K0With p r (SA A))
      (hP : Projection (ForcedUnitization (SA A)) (scalarLift (SA A) (scalarPart (SA A) x))),
      z.val = gen p hx - gen p hP → ∀ w, Frame x w →
      ∃ h : RelativeUnitary A (star (w 1) * loopAt x 0 + (1 - loopAt x 0)),
        clutch A z = AN10.ClutchMap.Spec.cls h) ∧
  (∀ (A : Type u) [NonUnitalCStarAlgebra A] {i j} {x : AugMat (SA A) (i+j)}
    (hx : Projection (ForcedUnitization (SA A)) x) (z : K0With p r (SA A))
    (hP : Projection (ForcedUnitization (SA A)) (scalarLift (SA A) (scalarPart (SA A) x))),
    z.val = gen p hx - gen p hP → loopAt x 0 = blockSum (1 : AugMat A i) (0 : AugMat A j) →
    ∀ w, Frame x w → ∀ (a : AugMat A i) (b : AugMat A j), w 1 = blockSum a b →
      ∃ h : RelativeUnitary A (star a), clutch A z = AN10.ClutchMap.Spec.cls h) ∧
  ∀ {B D : BasedSpace.{u}} {A R : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra R]
    (m : Model B A) (n : Model D R) (f : BasedMap D B),
    ∃ (φ : A →⋆ₙₐ[ℂ] R) (F : K0With p r A →+ K0With p r R) (G : K1 A →+ K1 R)
      (P : reduced ℂ B →+ reduced ℂ D)
      (Q : reduced ℂ (suspension B) →+ reduced ℂ (suspension D)),
      (∀ a, n.base.unit (inclusion _ (φ a)) = (m.base.unit (inclusion _ a)).comp f.hom) ∧
      SendsZero p r φ F ∧
      (∀ {i} {x : AugMat A i} (hx : RelativeUnitary A x),
        ∃ h : RelativeUnitary R (amplify (Unitization.starMap φ) x),
          G (AN10.ClutchMap.Spec.cls hx) = AN10.ClutchMap.Spec.cls h) ∧
      pullsReduced f P ∧ pullsReduced (suspMap f) Q ∧
      (∀ z, e n.base (P z) = F (e m.base z)) ∧
      ∀ z, ((e n.susp).trans (clutch R)) (Q z) = G (((e m.susp).trans (clutch A)) z)

def operatorType : Prop :=
  pairModels.{u} ∧ ∃ (l : projectionMonoid.{u}) (s : scalarRank.{u}) (k : unitaryGroup.{u}),
    absolute l s ∧ comparison l s k
end IndexGeometry.TOP05.Operator
