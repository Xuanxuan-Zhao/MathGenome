import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SignBundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Twisting

set_option autoImplicit false

namespace Specs.Geo0702.Spin.TopologicalSpin

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Twisting Specs.Geo0702.Spin.SignBundles
open Specs.Geo0702.Spin.Lines (Sign signBit)
open Specs.Geo0702.Spin.OrientationClass (SignBundle w1)
open Geo0702.CliffordSpec (SpinGroup)
open Geo0702.SpinStructureData (SpinCover TopologicalSpinStructure)
open Geo0702.DoubleObstruction.Spec
open Geo0702.Augmentation.Spec (GoodCover)
open P202Specs.SmallChainHomology (OpenCover)
open TopologicalSpace

universe u

abbrev Spin (n : ℕ) := ULift.{u} (SpinGroup n)
abbrev SO (n : ℕ) := ULift.{u} (Geo0702.SpinCoverSpec.MatrixGroup.SO n)
abbrev Signs := ULift.{u} Sign

variable {n : ℕ} {X Y P Q E W I : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace E] [TopologicalSpace W]
  {C : SpinCover n} {B : PrincipalBundle (SO n) Y P}

/-- Sign inclusion using the same identification of the kernel as the obstruction. -/
def IsSignInclusion (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (ι : Signs →* Spin n) : Prop :=
  ∀ a, ι a = D.sign (Multiplicative.ofAdd (signBit a.down))

def spinDoubleCoverType : Prop :=
  ∀ {n : ℕ} (C : SpinCover n),
    ∃ D : CentralDoubleCover (C.hom : Spin.{u} n →* SO.{u} n),
      ∃ ι : Signs.{u} →* Spin.{u} n,
        IsSignInclusion D ι ∧ CentralKernel ι C.hom ∧ LocallySplit (C.hom : Spin.{u} n →* SO.{u} n)

/-- The chosen principal SO bundle is the oriented orthonormal frame presentation. -/
def existenceType : Prop :=
  ∀ {n : ℕ} {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    (C : SpinCover n) (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (B : PrincipalBundle (SO n) Y P) (U : OpenCover (TopCat.of Y) I),
    GoodCover U → ∃! o : SingularClass Y, IsObstruction D B U o ∧
      (o = 0 ↔ ∃ (Q : Type u) (t : TopologicalSpace Q),
        letI := t
        Nonempty (TopologicalSpinStructure C B Q))

def ActsByTwisting (ι : Signs →* Spin n)
    (act : MulAction (Multiplicative (H1 Y)) (MarkedIsoClass C.hom B)) : Prop :=
  ∀ {Q E : Type u} [TopologicalSpace Q] [TopologicalSpace E]
    (L : MarkedLift C.hom B Q) (S : SignBundle Y E)
    (A : MarkedLift C.hom B (ContractTotal ι L.bundle S)), IsTwist ι S L A →
      liftClass A = act.smul (Multiplicative.ofAdd (w1 S)) (liftClass L)

def torsorType : Prop :=
  ∀ {n : ℕ} {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    (C : SpinCover n) (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (ι : Signs →* Spin n), IsSignInclusion D ι →
    ∀ (B : PrincipalBundle (SO n) Y P) (U : OpenCover (TopCat.of Y) I),
    GoodCover U →
    ∃ act : MulAction (Multiplicative (H1 Y)) (MarkedIsoClass C.hom B),
      ActsByTwisting ι act ∧ ∀ a b, ∃! h, act.smul h a = b

def transitionsType : Prop :=
  ∀ {n : ℕ} {Y P Q E I : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace E] [LinearOrder I]
    {C : SpinCover n} (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (ι : Signs →* Spin n), IsSignInclusion D ι →
    ∀ {B : PrincipalBundle (SO n) Y P} (L : MarkedLift C.hom B Q)
      (S : SignBundle Y E) (A : MarkedLift C.hom B (ContractTotal ι L.bundle S)),
      IsTwist ι S L A →
    ∀ {U : OpenCover (TopCat.of Y) I}
      (F : Presentation L.bundle U) (T : Presentation S U),
      ∃ F' : Presentation A.bundle U,
        (∀ i x, F'.sectionMap i x =
          contractMk ι L.bundle S ⟨(F.sectionMap i x, T.sectionMap i x),
            (F.over_base i x).trans (T.over_base i x).symm⟩) ∧
        ∀ i j x, F'.transitions.g i j x =
          D.sign (Multiplicative.ofAdd (signBit (T.transitions.g i j x).down)) *
            F.transitions.g i j x

def pullbackType : Prop :=
  ∀ {n : ℕ} {X Y P Q R I : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I] {C : SpinCover n}
    (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (ι : Signs →* Spin n), IsSignInclusion D ι →
    ∀ (U : OpenCover (TopCat.of Y) I), GoodCover U →
    ∀ {B : PrincipalBundle (SO n) Y P} (f : C(X, Y))
      (a : MulAction (Multiplicative (H1 Y)) (MarkedIsoClass C.hom B))
      (b : MulAction (Multiplicative (H1 X))
        (MarkedIsoClass C.hom (pullback B f f.continuous))),
      ActsByTwisting ι a → ActsByTwisting ι b →
      ∀ (h : H1 Y) (L : MarkedLift C.hom B Q) (L' : MarkedLift C.hom B R),
        a.smul (Multiplicative.ofAdd h) (liftClass L) = liftClass L' →
        b.smul (Multiplicative.ofAdd
            (Geo0702.Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom f) 1 h))
            (liftClass (pullbackLift L f f.continuous)) =
          liftClass (pullbackLift L' f f.continuous)

def markingType : Prop :=
  ∀ {n : ℕ} {Y P Q R W I : Type u} [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace W]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y] [LinearOrder I]
    {C : SpinCover n} (D : CentralDoubleCover (C.hom : Spin n →* SO n))
    (ι : Signs →* Spin n), IsSignInclusion D ι →
    ∀ (U : OpenCover (TopCat.of Y) I), GoodCover U →
    ∀ {B : PrincipalBundle (SO n) Y P} {B' : PrincipalBundle (SO n) Y W}
      (j : PrincipalIso B B')
      (a : MulAction (Multiplicative (H1 Y)) (MarkedIsoClass C.hom B))
      (b : MulAction (Multiplicative (H1 Y)) (MarkedIsoClass C.hom B')),
      ActsByTwisting ι a → ActsByTwisting ι b →
      ∀ h (L : MarkedLift C.hom B Q) (L' : MarkedLift C.hom B R),
        a.smul h (liftClass L) = liftClass L' →
        b.smul h (liftClass (changeMarking L j)) = liftClass (changeMarking L' j)

end Specs.Geo0702.Spin.TopologicalSpin
