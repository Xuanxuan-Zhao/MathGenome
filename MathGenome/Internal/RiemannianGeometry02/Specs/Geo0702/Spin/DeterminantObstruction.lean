import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCLift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ChernNormalization
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Bockstein

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.DeterminantObstruction

open _root_.Geo0702
open _root_.Geo0702.DoubleObstruction.Spec
open _root_.Geo0702.Augmentation.Spec (GoodCover)
open _root_.Geo0702.ChernNormalization.Spec (IsComplexThom firstChern)
open _root_.Geo0702.Bockstein.Spec (rho₂)
open _root_.P202Specs.SmallChainHomology (OpenCover)
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.SpinCLift

universe u v

abbrev SpinGroup (n : ℕ) := ULift.{u} (CliffordSpec.SpinGroup n)

def spinProjection {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    SpinGroup.{u} n →* FrameGroup.{u} n :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    ((SpinCoverSpec.frameCover hn e.val).comp MulEquiv.ulift.toMonoidHom)

def SpinCoverType : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n),
    Nonempty (CentralDoubleCover (spinProjection.{u} hn e))

def JointCoverType : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n),
    Nonempty (CentralDoubleCover (jointProjection.{u} hn e))

/-- The product formula in unitary frames on the common good cover. -/
def Formula : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I) (_ : GoodCover U)
    (L : LogClass.Spec.Presentation U)
    (hL : ∃ c, IsComplexThom L.val c)
    (F : UnitFrameBundle L.val) (product : JointTargetBundleType.{u})
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (J : CentralDoubleCover (jointProjection.{u} hn e))
    (o o' : SingularClass Y),
    IsObstruction D B U o →
    IsObstruction J (product B F.val).val U o' →
    o' = o + rho₂ (TopCat.of Y) (firstChern L.val hL)

/-- Both descriptions retain the same total space for the marked lift. -/
def MarkingEquivalence : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P Q : Type u} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {I : Type v} (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (L : HermitianLine Y I) (F : UnitFrameBundle L) (product : JointTargetBundleType.{u}),
    Nonempty (JointStructure product hn e B F Q) ↔
      Nonempty (PrescribedDeterminant (Q := Q) hn e B L)

/-- The criterion allows the total space of the lift to be constructed. -/
def PrescribedCriterion : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I) (_ : GoodCover U)
    (L : LogClass.Spec.Presentation U)
    (hL : ∃ c, IsComplexThom L.val c)
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (o : SingularClass Y), IsObstruction D B U o →
    ((∃ (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      Nonempty (PrescribedDeterminant (Q := Q) hn e B L.val)) ↔
      rho₂ (TopCat.of Y) (firstChern L.val hL) = o)


/-- A presentation in good-cover frames can be used even when the given
line was originally defined in a different atlas. -/
def FormulaInUnitFrames : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I) (_ : GoodCover U)
    {K : Type v} (L : HermitianLine Y K) (F : UnitFrameBundle L)
    (T : LogClass.Spec.Presentation U) (hT : ∃ c, IsComplexThom T.val c)
    (A : I → PrincipalChart F.val.proj F.val.action) (_ : LogClass.Spec.Induces T A)
    (product : JointTargetBundleType.{u})
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (J : CentralDoubleCover (jointProjection.{u} hn e))
    (o o' : SingularClass Y),
    IsObstruction D B U o →
    IsObstruction J (product B F.val).val U o' →
    o' = o + rho₂ (TopCat.of Y) (firstChern T.val hT)

def CriterionInUnitFrames : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P I : Type u} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [LinearOrder I]
    (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I) (_ : GoodCover U)
    {K : Type v} (L : HermitianLine Y K) (F : UnitFrameBundle L)
    (T : LogClass.Spec.Presentation U) (hT : ∃ c, IsComplexThom T.val c)
    (A : I → PrincipalChart F.val.proj F.val.action) (_ : LogClass.Spec.Induces T A)
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (o : SingularClass Y), IsObstruction D B U o →
    ((∃ (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      Nonempty (PrescribedDeterminant (Q := Q) hn e B L)) ↔
      rho₂ (TopCat.of Y) (firstChern T.val hT) = o)

/-- Apply the prescribed criterion to the determinant of any existing lift,
using unitary frames on the good cover to compute its Chern class. -/
def ExistingDeterminant : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    {Y P Q I : Type u} [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace P] [TopologicalSpace Q] [LinearOrder I]
    {B : PrincipalBundle (FrameGroup.{u} n) Y P}
    (S : Structure hn e B Q)
    (L : HermitianLine Y (↥S.bundle.charts)) (_ : DeterminantPresentation S.bundle L)
    (F : UnitFrameBundle L)
    (U : OpenCover (TopCat.of Y) I) (_ : GoodCover U)
    (T : LogClass.Spec.Presentation U) (hT : ∃ c, IsComplexThom T.val c)
    (A : I → PrincipalChart F.val.proj F.val.action) (_ : LogClass.Spec.Induces T A)
    (D : CentralDoubleCover (spinProjection.{u} hn e))
    (o : SingularClass Y), IsObstruction D B U o →
    rho₂ (TopCat.of Y) (firstChern T.val hT) = o

end Specs.Geo0702.Spin.DeterminantObstruction
