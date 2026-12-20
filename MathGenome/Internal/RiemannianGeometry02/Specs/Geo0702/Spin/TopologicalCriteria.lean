import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DeterminantObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCTwist
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CircleBundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.D03TopologicalSpin

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.TopologicalCriteria

open _root_.Geo0702
open _root_.Geo0702.SpinStructureData (SpinCover)
open _root_.Geo0702.DoubleObstruction.Spec (CentralDoubleCover IsObstruction SingularClass)
open _root_.Geo0702.Augmentation.Spec (GoodCover)
open _root_.Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open _root_.Geo0702.Bockstein.Spec (rho₂ beta)
open _root_.P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.Lines
open Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.Twisting
open Specs.Geo0702.Spin.SpinCTwist (centralCircle)
open Specs.Geo0702.Spin.LineBundles (Presents reindex)
open TopologicalSpace

universe u

abbrev H2 (Y : Type u) [TopologicalSpace Y] := Bockstein.Spec.H ℤ (TopCat.of Y) 2

variable {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P] {n : ℕ}

/-- The ordered Clifford frame identification underlying both lifting problems. -/
def frameIdentification (C : SpinCover n) : FrameIdentification n :=
  ⟨C.identification, C.standardFrame⟩

abbrev SpinCLift (C : SpinCover n) (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (Q : Type u) [TopologicalSpace Q] :=
  Structure C.rank (frameIdentification C) B Q

abbrev SpinCClasses (C : SpinCover n) (B : PrincipalBundle (FrameGroup.{u} n) Y P) :=
  MarkedIsoClass (frameProjection C.rank (frameIdentification C)) B

/-- The action of a Chern class is given by the contracted product with
the unit circle bundle of any line representing that class. -/
def CircleActs (C : SpinCover n) (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (c : LineClasses Y → H2 Y)
    (a : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B)) : Prop :=
  ∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E] (S : SpinCLift C B Q)
    (L : HermitianLine Y Y) (F : PrincipalBundle UnitGroup.{u} Y E),
    Presents L F →
    ∀ (A : SpinCLift C B (ContractTotal (centralCircle n) S.bundle F)),
    IsTwist (centralCircle n) F S A →
      liftClass A = a.smul (Multiplicative.ofAdd (c (ofLine L))) (liftClass S)

/-- On the good cover the same obstruction controls Spin and Spin-c lifts. -/
def Criteria : Prop :=
  ∀ {n : ℕ} {Y P I : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (C : SpinCover n) (D : CentralDoubleCover (C.hom : TopologicalSpin.Spin n →* FrameGroup n))
    (B : PrincipalBundle (FrameGroup.{u} n) Y P) (U : OpenCover (TopCat.of Y) I),
    GoodCover U → LocallyFinite U.sets →
    ∃! o : SingularClass Y, IsObstruction D B U o ∧
      (o = 0 ↔ ∃ (Q : Type u) (t : TopologicalSpace Q),
        letI := t
        Nonempty (SpinStructureData.TopologicalSpinStructure C B Q)) ∧
      (beta (TopCat.of Y) o = 0 ↔ ∃ (Q : Type u) (t : TopologicalSpace Q),
        letI := t
        Nonempty (SpinCLift C B Q))

/-- The reduction of the first Chern class of every actual determinant. -/
def DeterminantReduction : Prop :=
  ∀ {n : ℕ} {Y P Q I : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [LinearOrder I]
    (C : SpinCover n) (D : CentralDoubleCover (C.hom : TopologicalSpin.Spin n →* FrameGroup n))
    (B : PrincipalBundle (FrameGroup.{u} n) Y P) (U : OpenCover (TopCat.of Y) I),
    GoodCover U → ∀ (o : SingularClass Y), IsObstruction D B U o →
    ∀ (c : LineClasses Y → H2 Y), IsClassification.{u,u} (X := TopCat.of Y) c →
    ∀ (S : SpinCLift C B Q) (L : HermitianLine Y (↥S.bundle.charts)),
      DeterminantPresentation S.bundle L → rho₂ (TopCat.of Y) (c (ofLine L)) = o

/-- Every integral lift of the obstruction is realized by a determinant. -/
def DeterminantRealization : Prop :=
  ∀ {n : ℕ} {Y P I : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (C : SpinCover n) (D : CentralDoubleCover (C.hom : TopologicalSpin.Spin n →* FrameGroup n))
    (B : PrincipalBundle (FrameGroup.{u} n) Y P) (U : OpenCover (TopCat.of Y) I),
    GoodCover U → LocallyFinite U.sets →
    ∀ (o : SingularClass Y), IsObstruction D B U o →
    ∀ (c : LineClasses Y → H2 Y), IsClassification.{u,u} (X := TopCat.of Y) c →
    ∀ d : H2 Y, rho₂ (TopCat.of Y) d = o →
    ∃ (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      ∃ (S : SpinCLift C B Q) (L : HermitianLine Y (↥S.bundle.charts)),
        DeterminantPresentation S.bundle L ∧ c (ofLine L) = d

def CircleTorsor : Prop :=
  ∀ {n : ℕ} {Y P I : Type u} [TopologicalSpace Y] [MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (C : SpinCover n) (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I), GoodCover U → LocallyFinite U.sets →
    ∀ (c : LineClasses Y → H2 Y), IsClassification.{u,u} (X := TopCat.of Y) c →
    ∃ a : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B),
      CircleActs C B c a ∧ ∀ s t, ∃! h, a.smul h s = t

def CirclePullback : Prop :=
  ∀ {n : ℕ} {X Y P Q I J : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MetrizableSpace X] [MetrizableSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    [LinearOrder I] [LinearOrder J]
    (C : SpinCover n) (U : OpenCover (TopCat.of X) I) (V : OpenCover (TopCat.of Y) J),
    GoodCover U → LocallyFinite U.sets → GoodCover V → LocallyFinite V.sets →
    ∀ {cX : LineClasses X → H2 X} {cY : LineClasses Y → H2 Y},
    IsClassification.{u,u} (X := TopCat.of X) cX → IsClassification.{u,u} (X := TopCat.of Y) cY →
    ∀ {B : PrincipalBundle (FrameGroup.{u} n) Y P} (f : C(X, Y))
      (aY : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B))
      (aX : MulAction (Multiplicative (H2 X)) (SpinCClasses C (pullback B f f.continuous))),
      CircleActs C B cY aY → CircleActs C (pullback B f f.continuous) cX aX →
      ∀ {R : Type u} [TopologicalSpace R] (h : H2 Y)
        (S : SpinCLift C B Q) (T : SpinCLift C B R),
        aY.smul (Multiplicative.ofAdd h) (liftClass S) = liftClass T →
        aX.smul (Multiplicative.ofAdd
          (Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2 h))
          (liftClass (pullbackLift S f f.continuous)) =
            liftClass (pullbackLift T f f.continuous)

def CircleMarking : Prop :=
  ∀ {n : ℕ} {Y P P' Q R : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace P'] [TopologicalSpace Q] [TopologicalSpace R]
    (C : SpinCover n) {B : PrincipalBundle (FrameGroup.{u} n) Y P}
    {B' : PrincipalBundle (FrameGroup.{u} n) Y P'} (j : PrincipalIso B B')
    {c : LineClasses Y → H2 Y}, IsClassification.{u,u} (X := TopCat.of Y) c →
    ∀ (a : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B))
      (b : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B')),
      CircleActs C B c a → CircleActs C B' c b →
      ∀ h (S : SpinCLift C B Q) (T : SpinCLift C B R),
        a.smul h (liftClass S) = liftClass T →
        b.smul h (liftClass (changeMarking S j)) = liftClass (changeMarking T j)

abbrev SignTorsor := TopologicalSpin.torsorType.{u}
abbrev SignPullback := TopologicalSpin.pullbackType.{u}
abbrev SignMarking := TopologicalSpin.markingType.{u}

end Specs.Geo0702.Spin.TopologicalCriteria
