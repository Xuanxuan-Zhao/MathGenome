import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LineBundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.OrientationClass
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Augmentation
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Metrizable.Basic

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.SignBundles

open Set TopologicalSpace
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.LineBundles Specs.Geo0702.Spin.OrientationClass
open P202Specs.SingularChains P202Specs.SmallChainHomology
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.Cohomology.Spec (Absolute pullback)
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.LieBracketData

universe u v
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev SignCover (X : Type u) [TopologicalSpace X] := PrincipalClasses (ULift.{u} Sign) X
abbrev RealClasses (X : Type u) [TopologicalSpace X] :=
  Classes (ContinuousRegularity (G := Sign) (X := X))
abbrev H1 (X : Type u) [TopologicalSpace X] := Absolute F₂ (TopCat.of X) 1

def principalCover {I : Type u} (U : OpenCover (TopCat.of X) I) : Cover I X :=
  ⟨U.sets, U.isOpen, U.covers⟩

/-- The local zero-cochains comparing pointwise vectors to local frames. -/
def TransitionComparison : Prop :=
  ∀ {X P I : Type u} [TopologicalSpace X] [TopologicalSpace P]
    {U : Cover I X} {B : SignBundle X P} (A : Charts U B)
    (C : Cocycle U (ULift.{u} Sign)), A.Realizes C →
    ∀ (s : UnitVectorChoice B),
    ∃ b : (i : I) → U.U i → F₂,
      (∀ i j (x : ↥(U.U i ∩ U.U j)),
        signBit (C.g i j x).down = b i ⟨x.val, x.property.1⟩ - b j ⟨x.val, x.property.2⟩) ∧
      ∀ i (e : Simplex (TopCat.of X) 1) (he : ∀ t, edgePath e t ∈ U.U i),
        discrepancy B s e =
          b i ⟨edgePath e 1, he 1⟩ - b i ⟨edgePath e 0, he 0⟩

/-- Classification on a fixed good cover by constant signs on overlaps. -/
def CoverClassification : Prop :=
  ∀ {X I : Type u} [TopologicalSpace X] [MetrizableSpace X] [LocallyPathConnectedSpace X]
    [LinearOrder I] (U : OpenCover (TopCat.of X) I), GoodCover U →
    let V := principalCover U
    (∀ {P : Type u} [TopologicalSpace P] (B : SignBundle X P),
      ∃ c : I → PrincipalChart B.proj B.action,
        ∃ h : ∀ i, (c i).baseSet = V.U i,
        ∃ C : Cocycle V (ULift.{u} Sign), (prescribedCharts B V c h).Realizes C) ∧
    (∀ C : Cocycle V (ULift.{u} Sign),
      (∀ i j (x y : ↥(V.U i ∩ V.U j)), C.g i j x = C.g i j y) ∧
      ∃ (P : Type u) (t : TopologicalSpace P),
        letI := t
        ∃ (B : SignBundle X P) (A : Charts V B), A.Realizes C) ∧
    (∀ {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
      {B : SignBundle X P} {D : SignBundle X Q}
      (A : Charts V B) (F : Charts V D) (C E : Cocycle V (ULift.{u} Sign)),
      A.Realizes C → F.Realizes E →
      (Nonempty (PrincipalIso B D) ↔
        ∃ a : I → ULift.{u} Sign, Compatible C E (fun i _ => a i)))

/-- The group operation is tensor product, and the isomorphism is the singular
edge-discrepancy class of the unit frame bundle. -/
def TopologicalClassification : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [LocallyPathConnectedSpace X]
    {I : Type v} [LinearOrder I] (U : OpenCover (TopCat.of X) I), GoodCover U →
    ∃ (_ : CommGroup (RealClasses X))
      (e : RealClasses X ≃* Multiplicative (H1 X))
      (p : RealClasses X ≃ SignCover X),
      (∀ T V : Presentation (ContinuousRegularity (G := Sign) (X := X)), ∃ h,
        (Quot.mk _ T : RealClasses X) * Quot.mk _ V =
          Quot.mk _ ⟨reindex (tensor T.val V.val), h⟩) ∧
      ∀ (T : Presentation (ContinuousRegularity (G := Sign) (X := X)))
        (B : PrincipalObject (ULift.{u} Sign) X),
        letI := B.topology
        Presents T.val B.bundle →
          p (Quot.mk _ T) = Quot.mk _ B ∧
            e (Quot.mk _ T) = Multiplicative.ofAdd (w1 B.bundle)

/-- The cohomology class commutes with pullback of the actual sign bundle. -/
def NaturalClassification : Prop :=
  ∀ {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    (B : SignBundle X P) (f : C(Y, X)),
    w1 (Specs.Geo0702.Core.Principal.pullback B f f.continuous) =
      Geo0702.Cohomology.Spec.pullback F₂ (TopCat.ofHom f) 1 (w1 B)

/-- In the local product of a sign cover, continuous sign coordinates are smooth. -/
def SmoothSignCoordinates : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ModelKind}
    (S : SmoothManifold n a X) (L : SmoothManifold 0 .euclidean (ULift.{u} Sign))
    (V : Set X) (hV : IsOpen V) (s : C(V, ULift.{u} Sign)),
    OverlapScalarSmooth S s ∧ IsSmoothMap (openManifold S V hV) L s

/-- Passage to the continuous presentation preserves every representative and
gives a bijection. Thus the continuous classification gives the same smooth class. -/
def SmoothForgetClassification : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ModelKind}
    (S : SmoothManifold n a X),
    ∃ e : Classes (SmoothRegularity (K := ℝ) S) ≃ RealClasses X,
    ∀ T : Presentation (SmoothRegularity (K := ℝ) S), ∃ h,
      e (Quot.mk _ T) = Quot.mk _ ⟨T.val, h⟩


/-- Smooth line and principal sign classes have the same classification as
the underlying continuous sign bundles, with tensor product on line classes. -/
def SmoothPrincipalClassification : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    {n : ℕ} {a : ModelKind} (S : SmoothManifold n a X)
    (L : SmoothManifold 0 .euclidean (ULift.{u} Sign)) (H : LieGroupStructure L)
    {I : Type v} [LinearOrder I] (U : OpenCover (TopCat.of X) I), GoodCover U →
    ∃ (_ : CommGroup (Classes (SmoothRegularity (K := ℝ) S)))
      (e : Classes (SmoothRegularity (K := ℝ) S) ≃* Multiplicative (H1 X))
      (p : Classes (SmoothRegularity (K := ℝ) S) ≃ SmoothPrincipalClasses (S := S) H),
      (∀ T V : Presentation (SmoothRegularity (K := ℝ) S), ∃ h,
        (Quot.mk _ T : Classes (SmoothRegularity (K := ℝ) S)) * Quot.mk _ V =
          Quot.mk _ ⟨reindex (tensor T.val V.val), h⟩) ∧
      ∀ (T : Presentation (SmoothRegularity (K := ℝ) S))
        (B : SmoothPrincipalObject S L H),
        letI := B.topology
        Presents T.val B.bundle.toPrincipalBundle →
          p (Quot.mk _ T) = Quot.mk _ B ∧
            e (Quot.mk _ T) = Multiplicative.ofAdd (w1 B.bundle.toPrincipalBundle)

/-- Continuous lifts through a smooth sign principal bundle are smooth.
The domain may, in particular, be an open set carrying a smooth frame. -/
def SmoothLifts : Prop :=
  ∀ {X Y P : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    {n m : ℕ} {a b : ModelKind} (S : SmoothManifold n a X) (R : SmoothManifold m b Y)
    (L : SmoothManifold 0 .euclidean (ULift.{u} Sign)) (H : LieGroupStructure L)
    (B : SmoothPrincipalBundle S L H P) (f : Y → X) (_ : IsSmoothMap R S f)
    (s : C(Y, P)), B.proj ∘ s = f → IsSmoothMap R B.totalManifold s

end Specs.Geo0702.Spin.SignBundles
