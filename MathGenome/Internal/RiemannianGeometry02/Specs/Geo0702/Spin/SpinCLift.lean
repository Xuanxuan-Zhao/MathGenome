import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCGroup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Lines

/-! Spin-c lifts of the oriented orthonormal frame bundle and their determinant data. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.SpinCLift

open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Lines
open _root_.Geo0702
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.BundleData
open Set
open scoped Manifold ContDiff

universe u v w

abbrev SpinCGroup (n : ℕ) := ULift.{u} (SpinCSpec.SpinC n)
abbrev FrameGroup (n : ℕ) := ULift.{u} (SpinCoverSpec.MatrixGroup.SO n)
abbrev UnitGroup := ULift.{u} Circle

/-- The frame group is written as matrices in the fixed ordered orthonormal basis. -/
abbrev FrameIdentification (n : ℕ) :=
  {e : _root_.Geo0702.SpinActionSpec.SO n ≃* SpinCoverSpec.MatrixGroup.SO n //
    SpinCoverSpec.IsFrameEquiv e}

def frameProjection {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    SpinCGroup.{u} n →* FrameGroup.{u} n :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    ((e.val.toMonoidHom.comp (SpinCSpec.projection n hn)).comp MulEquiv.ulift.toMonoidHom)

def determinantCharacter (n : ℕ) : SpinCGroup.{u} n →* UnitGroup.{u} :=
  MulEquiv.ulift.symm.toMonoidHom.comp
    ((SpinCSpec.determinant n).comp MulEquiv.ulift.toMonoidHom)

def jointProjection {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n) :
    SpinCGroup.{u} n →* (FrameGroup.{u} n × UnitGroup.{u}) :=
  (frameProjection hn e).prod (determinantCharacter n)

variable {Y P Q D : Type u} [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Q] [TopologicalSpace D] {n : ℕ}

/-- The oriented Euclidean bundle is represented by the standard bundle of P. -/
abbrev Structure (hn : 2 ≤ n) (e : FrameIdentification n)
    (P₀ : PrincipalBundle (FrameGroup.{u} n) Y P) (Q : Type u) [TopologicalSpace Q] :=
  MarkedLift (frameProjection hn e) P₀ Q

/-- The associated Hermitian line has local unitary transitions obtained by
applying the determinant to the spin-c transitions, with the original cover. -/
def DeterminantPresentation (B : PrincipalBundle (SpinCGroup.{u} n) Y Q)
    (T : HermitianLine Y (↥B.charts)) : Prop :=
  (T.baseSet = fun i => i.val.baseSet) ∧
  (∀ (i j : ↥B.charts) (x : Y) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet),
    T.g i j x = (determinantCharacter n (i.val.transition j.val ⟨x, hi, hj⟩)).down) ∧
  ∀ (i j : ↥B.charts) (x : Y), x ∉ i.val.baseSet ∩ j.val.baseSet → T.g i j x = 1

abbrev DeterminantLineType :=
  ∀ {n : ℕ} {Y Q : Type u} [TopologicalSpace Y] [TopologicalSpace Q]
    (B : PrincipalBundle (SpinCGroup.{u} n) Y Q),
    {T : HermitianLine Y (↥B.charts) // DeterminantPresentation B T}

variable {m : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
  {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
  {LH : SmoothManifold (SpinCoverSpec.MatrixGroup.dim n) .euclidean (FrameGroup.{u} n)}
  {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} {UU : LieGroupStructure LU}

/-- The frame marking and its homomorphism are smooth for the specified Lie atlases. -/
abbrev SmoothStructure (hn : 2 ≤ n) (e : FrameIdentification n)
    (P₀ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
    (GG : LieGroupStructure LG) (Q : Type u) [TopologicalSpace Q] :=
  SmoothMarkedLift (frameProjection hn e) P₀ LG GG Q

abbrev SmoothDeterminantLineType :=
  ∀ {n m : ℕ} {a : ModelKind} {Y Q : Type u} [TopologicalSpace Y] [TopologicalSpace Q]
    {S : SmoothManifold m a Y}
    {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
    {GG : LieGroupStructure LG} (B : SmoothPrincipalBundle S LG GG Q)
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u}),
    LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    IsSmoothMap LG LU (determinantCharacter n) →
    {T : SmoothHermitianLine S (↥B.charts) //
       DeterminantPresentation B.toPrincipalBundle T.toUnitTransitions}

/-- In unit charts an isomorphism of Hermitian lines is multiplication by
unit scalars. The function a j i sends i-coordinates to j-coordinates. -/
structure UnitaryIso {I : Type v} {J : Type w}
    (T : HermitianLine Y I) (L : HermitianLine Y J) where
  scalar : (j : J) → (i : I) → ↥(T.baseSet i ∩ L.baseSet j) → Circle
  continuous_scalar : ∀ j i, Continuous (scalar j i)
  compatible : ∀ i i' j j' x (hi : x ∈ T.baseSet i) (hi' : x ∈ T.baseSet i')
    (hj : x ∈ L.baseSet j) (hj' : x ∈ L.baseSet j'),
    scalar j i ⟨x, hi, hj⟩ * T.g i i' x = L.g j j' x * scalar j' i' ⟨x, hi', hj'⟩

structure SmoothUnitaryIso {I : Type v} {J : Type w}
    (T : SmoothHermitianLine S I) (L : SmoothHermitianLine S J)
    extends UnitaryIso T.toUnitTransitions L.toUnitTransitions where
  smooth_scalar : ∀ j i,
    ∃ f : Y → ℂ, SmoothOnBase S f (T.baseSet i ∩ L.baseSet j) ∧
      ∀ x : ↥(T.baseSet i ∩ L.baseSet j), f x = (scalar j i x : ℂ)

/-- A marked frame lift together with an identification with the prescribed line. -/
structure PrescribedDeterminant {J : Type v} (hn : 2 ≤ n) (e : FrameIdentification n)
    (P₀ : PrincipalBundle (FrameGroup.{u} n) Y P) (L : HermitianLine Y J) where
  lift : Structure hn e P₀ Q
  determinant : HermitianLine Y (↥lift.bundle.charts)
  determinant_formula : DeterminantPresentation lift.bundle determinant
  identify : UnitaryIso determinant L

structure SmoothPrescribedDeterminant {J : Type v} (hn : 2 ≤ n)
    (e : FrameIdentification n) (P₀ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
    (GG : LieGroupStructure LG) (L : SmoothHermitianLine S J) where
  lift : SmoothStructure hn e P₀ LG GG Q
  determinant : SmoothHermitianLine S (↥lift.bundle.charts)
  determinant_formula : DeterminantPresentation lift.bundle.toPrincipalBundle
    determinant.toUnitTransitions
  identify : SmoothUnitaryIso determinant L

/-- The total space of the joint target, with the subspace topology. -/
abbrev JointTarget {G H : Type u} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (B : PrincipalBundle G Y P) (C : PrincipalBundle H Y D) :=
  PullbackTotal C B.proj

abbrev JointTargetBundleType :=
  ∀ {Y P D G H : Type u} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace D]
    [TopologicalSpace G] [TopologicalSpace H] [Group G] [Group H]
    (B : PrincipalBundle G Y P) (C : PrincipalBundle H Y D),
    {J : PrincipalBundle (G × H) Y (JointTarget B C) //
      (∀ z, J.proj z = B.proj z.val.1) ∧
      (∀ z g, (J.action.act z g).val = (B.action.act z.val.1 g.1, C.action.act z.val.2 g.2))}

/-- The unit circle bundle really is the bundle of unitary frames of L. -/
abbrev UnitFrameBundle {J : Type v} (L : HermitianLine Y J) :=
  {B : FramePrincipalType (liftTransitions L) //
    FramePrincipalFormula (liftTransitions L) B}

/-- Joint marking with target the fibre product of the frame and unit bundles. -/
abbrev JointStructure {J : Type v} (product : JointTargetBundleType.{u}) (hn : 2 ≤ n)
    (e : FrameIdentification n) (P₀ : PrincipalBundle (FrameGroup.{u} n) Y P)
    {L : HermitianLine Y J} (U : UnitFrameBundle L)
    (Q : Type u) [TopologicalSpace Q] :=
  MarkedLift (jointProjection hn e) (product P₀ U.val).val Q

/-- The smooth unit-circle bundle carries the smooth structure of the unit
charts of L. The underlying bundle is the actual unit-frame core. -/
abbrev SmoothUnitFrameBundle {J : Type v} (L : SmoothHermitianLine S J)
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u}) (UU : LieGroupStructure LU) :=
  let T := liftTransitions L.toUnitTransitions
  letI := (frameCore T).toTopologicalSpace
  {B : SmoothPrincipalBundle S LU UU (frameCore T).TotalSpace //
    FramePrincipalFormula T B.toPrincipalBundle}

/-- The marking into the smooth fibre product is smooth componentwise, the
smooth-map test for a fibre product in local bundle charts. -/
structure SmoothJointStructure {J : Type v} (product : JointTargetBundleType.{u})
    (hn : 2 ≤ n) (e : FrameIdentification n) (P₀ : SmoothPrincipalBundle S LH HH P)
    (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
    (GG : LieGroupStructure LG) {L : SmoothHermitianLine S J}
    (U : SmoothUnitFrameBundle L LU UU) where
  bundle : SmoothPrincipalBundle S LG GG Q
  marking : JointStructure product hn e P₀.toPrincipalBundle
    (L := L.toUnitTransitions) ⟨U.val.toPrincipalBundle, U.property⟩ Q
  underlying : marking.bundle = bundle.toPrincipalBundle
  smooth_frame_character : IsSmoothMap LG LH (frameProjection hn e)
  smooth_determinant_character : IsSmoothMap LG LU (determinantCharacter n)
  smooth_frame_mark : IsSmoothMap bundle.totalManifold P₀.totalManifold
    (fun q => (marking.mark q).val.1)
  smooth_unit_mark : IsSmoothMap bundle.totalManifold U.val.totalManifold
    (fun q => (marking.mark q).val.2)

abbrev ConstructUnitFrameBundle :=
  ∀ {Y : Type u} [TopologicalSpace Y] {J : Type v} (L : HermitianLine Y J),
    UnitFrameBundle L

abbrev ConstructSmoothUnitFrameBundle :=
  ∀ {Y : Type u} [TopologicalSpace Y] {J : Type u} {m : ℕ} {a : ModelKind}
    {S : SmoothManifold m a Y} (L : SmoothHermitianLine S J)
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u}) (UU : LieGroupStructure LU),
    LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    SmoothUnitFrameBundle L LU UU

/-! Binding types. -/
abbrev FrameIdentificationType := type_of% @FrameIdentification
abbrev FrameIdentificationValue : FrameIdentificationType := @FrameIdentification
abbrev frameProjectionType := type_of% @frameProjection
abbrev frameProjectionValue : frameProjectionType := @frameProjection
abbrev determinantCharacterType := type_of% @determinantCharacter
abbrev determinantCharacterValue : determinantCharacterType := @determinantCharacter
abbrev jointProjectionType := type_of% @jointProjection
abbrev jointProjectionValue : jointProjectionType := @jointProjection
abbrev DeterminantPresentationType := type_of% @DeterminantPresentation
abbrev DeterminantPresentationValue : DeterminantPresentationType := @DeterminantPresentation
abbrev StructureType := type_of% @Structure
abbrev StructureValue : StructureType := @Structure
abbrev SmoothStructureType := type_of% @SmoothStructure
abbrev SmoothStructureValue : SmoothStructureType := @SmoothStructure
abbrev UnitaryIsoType := type_of% @UnitaryIso
abbrev UnitaryIsoValue : UnitaryIsoType := @UnitaryIso
abbrev SmoothUnitaryIsoType := type_of% @SmoothUnitaryIso
abbrev SmoothUnitaryIsoValue : SmoothUnitaryIsoType := @SmoothUnitaryIso
abbrev PrescribedDeterminantType := type_of% @PrescribedDeterminant
abbrev PrescribedDeterminantValue : PrescribedDeterminantType := @PrescribedDeterminant
abbrev SmoothPrescribedDeterminantType := type_of% @SmoothPrescribedDeterminant
abbrev SmoothPrescribedDeterminantValue : SmoothPrescribedDeterminantType := @SmoothPrescribedDeterminant
abbrev JointTargetType := type_of% @JointTarget
abbrev JointTargetValue : JointTargetType := @JointTarget
abbrev UnitFrameBundleType := type_of% @UnitFrameBundle
abbrev UnitFrameBundleValue : UnitFrameBundleType := @UnitFrameBundle
abbrev SmoothUnitFrameBundleType := type_of% @SmoothUnitFrameBundle
abbrev SmoothUnitFrameBundleValue : SmoothUnitFrameBundleType := @SmoothUnitFrameBundle
abbrev JointStructureType := type_of% @JointStructure
abbrev JointStructureValue : JointStructureType := @JointStructure
abbrev SmoothJointStructureType := type_of% @SmoothJointStructure
abbrev SmoothJointStructureValue : SmoothJointStructureType := @SmoothJointStructure

def JointProjectionContinuous : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n), Continuous (jointProjection.{u} hn e)

def JointProjectionOnRepresentatives : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (s : _root_.Geo0702.CliffordSpec.SpinGroup n) (z : Circle),
    jointProjection.{u} hn e ⟨SpinCSpec.classOf n (s, z)⟩ =
      (⟨SpinCoverSpec.frameCover hn e.val s⟩, ⟨z ^ 2⟩)

def SmoothDeterminantCharacterType : Prop :=
  ∀ {n : ℕ} [ChartedSpace (SpinCSpec.Coord n) (SpinCSpec.SpinC n)]
    [IsManifold (SpinCSpec.Model n) ∞ (SpinCSpec.SpinC n)]
    (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
    (LU : SmoothManifold 1 .euclidean UnitGroup.{u}),
    LG.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (transportAtlas Homeomorph.ulift.symm (SpinCSpec.standardAtlas n)) →
    LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    ContMDiff (SpinCSpec.Model n) (𝓡 1) ∞ (SpinCSpec.determinant n) →
    IsSmoothMap LG LU (determinantCharacter n)

def ExistsSmoothDeterminantCharacterType : Prop :=
  ∀ {n : ℕ} (_hn : 2 ≤ n) (_e : FrameIdentification n)
    (_K : SpinCoverSpec.MatrixGroup.CayleyGroupAtlas n
      (Matrix.specialOrthogonalGroup (Fin n) ℝ)),
    ∃ (LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n))
      (LU : SmoothManifold 1 .euclidean UnitGroup.{u}),
      LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas ∧
      IsSmoothMap LG LU (determinantCharacter n)

end Specs.Geo0702.Spin.SpinCLift
