import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothDeterminant
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWClassification
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SmoothCoverLift
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DeterminantObstruction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

noncomputable section

namespace Geo0702.Spin.SmoothDeterminant

open _root_.SmoothManifolds (ModelKind differential_product manifoldContDiff_id)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds.LieBrackets (constant_smooth)
open P202.MetricData P202.ConnectionData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open Specs.Geo0702.Spin.Lines Specs.Geo0702.Spin.Lifts Specs.Geo0702.Spin.SpinCLift
open Specs.Geo0702.Spin.FrameTransport Specs.Geo0702.Spin.SmoothDeterminant
open Specs.Geo0702.Spin.TopologicalCriteria (H2 frameIdentification)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Geo0702.SpinStructureData (SpinCover)
open Geo0702.Bockstein.Spec (rho₂)
open Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Set

universe u

open private lineCharts coord isoOfUnitProjection
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DeterminantObstruction
open private ofLine_unitary unitaryOfCharts from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TopologicalCriteria
open private hasThom from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CircleBundles

private theorem topologicalCriterion
    {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S)
    (o : TangentOrientation S)
    (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
    {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1)) .euclidean
      (FrameGroup.{u} (m + 1))}
    {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
    (C : SpinCover (m + 1))
    {J : Type u} (L : HermitianLine M J)
    (c : LineClasses M → H2 M) (hc : IsClassification.{u,u} (X := TopCat.of M) c) :
    letI := F.topology
    (∃ (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      Nonempty (PrescribedDeterminant (Q := Q) C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
        F.bundle.toPrincipalBundle L)) ↔
      rho₂ (TopCat.of M) (c (ofLine L)) = w B.val 2 (by decide) C.rank := by
  classical
  letI := F.topology
  letI := (tangentRealization S).space.topology
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  letI : TopologicalSpace.MetrizableSpace M := inferInstance
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  obtain ⟨I, U, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f, h, _, hf, hh⟩ :=
    CWClassification.existsNerveModel S g
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, _, _, _, _, α, ord, W, _, _, _, hW, hobs, _⟩ :=
    CWClassification.spinClassification S g o B F C U f h hf hh
  letI := ord
  let E := SpinCLift.unitFrameBundle L
  obtain ⟨A, T, hA⟩ := LogClass.frames E.val W hW
  let hT := hasThom hW T
  let charts := lineCharts E
  have hclass : ofLine L = ofLine T.val :=
    ofLine_unitary (unitaryOfCharts E.val L T.val charts.val A charts.property.1
      (fun i => (hA.1 i).trans (congrFun T.property i).symm) charts.property.2 hA.2)
  rw [hclass, hc.thom hW T hT]
  exact DeterminantObstruction.criterionInUnitFrames C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
    F.bundle.toPrincipalBundle W hW L E T hT A hA D _ hobs


open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private smooth_chartPoint smooth_chartCoord smooth_act smooth_mul smooth_equivariant_of_sections
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence
open private chartCoord from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TwistingSmoothCoherence

section Markings

variable {n m : ℕ} {a : ModelKind} {Y P Q J : Type u}
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
  {S : SmoothManifold m a Y}
  {LG : SmoothManifold (SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
  {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim n) .euclidean (FrameGroup.{u} n)}
  {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} {UU : LieGroupStructure LU}
  {L : SmoothHermitianLine S J} (U : SmoothUnitFrameBundle L LU UU)

local instance : TopologicalSpace (frameCore (liftTransitions L.toUnitTransitions)).TotalSpace :=
  (frameCore (liftTransitions L.toUnitTransitions)).toTopologicalSpace

private theorem lineChart_mem (j : J) :
    ((lineCharts (L := L.toUnitTransitions)
      ⟨U.val.toPrincipalBundle, U.property⟩).val j) ∈ U.val.charts := by
  exact U.property.2.2.choose_spec.1.symm ▸ mem_range_self j

private theorem smooth_section_on
    {K E : Type u} [Group K] [TopologicalSpace K] [TopologicalSpace E] {d : ℕ}
    {LK : SmoothManifold d .euclidean K} {KK : LieGroupStructure LK}
    (B : SmoothPrincipalBundle S LK KK E)
    (c : PrincipalChart B.proj B.action) (hc : c ∈ B.charts)
    {V : Set Y} (hV : IsOpen V) (hle : V ⊆ c.baseSet) :
    IsSmoothMap (openManifold S V hV) B.totalManifold (fun x => Specs.Geo0702.Core.Principal.PrincipalChart.section c (inclusion hle x)) := by
  have hi : IsSmoothMap (openManifold S V hV) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S V hV).choose_spec.2.2
  exact smooth_chartPoint B c hc (inclusion hle) (fun _ => 1)
    (smooth_to_open c.isOpen_baseSet Subtype.val hi (fun x => hle x.property))
    (constant_smooth _ 1)

private theorem smoothIsoOfUnitProjection
    (hLU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (B : SmoothPrincipalBundle S LG GG Q)
    {T : SmoothHermitianLine S (↥B.charts)}
    (hT : DeterminantPresentation B.toPrincipalBundle T.toUnitTransitions)
    (f : C(Q, (frameCore (liftTransitions L.toUnitTransitions)).TotalSpace)) (hsm : IsSmoothMap B.totalManifold U.val.totalManifold f)
    (hf : ∀ q, U.val.proj (f q) = B.proj q)
    (he : ∀ q g, f (B.action.act q g) = U.val.action.act (f q) (determinantCharacter n g)) :
    Nonempty (SmoothUnitaryIso T L) := by
  let F : UnitFrameBundle L.toUnitTransitions := ⟨U.val.toPrincipalBundle, U.property⟩
  refine ⟨⟨isoOfUnitProjection F hT f hf he, ?_⟩⟩
  intro j i
  let V := T.baseSet i ∩ L.baseSet j
  have hV : IsOpen V := (T.isOpen_baseSet i).inter (L.isOpen_baseSet j)
  let c := (lineCharts F).val j
  have hc : c ∈ U.val.charts := lineChart_mem U j
  have hi : V ⊆ i.val.baseSet := fun x hx => (congrFun hT.1 i) ▸ hx.1
  let s (x : V) := Specs.Geo0702.Core.Principal.PrincipalChart.section i.val (inclusion hi x)
  have hs : IsSmoothMap (openManifold S V hV) B.totalManifold s :=
    smooth_section_on B i.val i.property hV hi
  have hmem (x : V) : U.val.proj (f (s x)) ∈ c.baseSet := by
    have hbase : B.proj (s x) = x.val :=
      Specs.Geo0702.Core.Principal.PrincipalChart.section_proj i.val (inclusion hi x)
    have hx : x.val ∈ c.baseSet :=
      ((lineCharts F).property.1 j).symm ▸ x.property.2
    exact (hf (s x)).trans hbase ▸ hx
  let b (x : V) := coord c (f (s x)) (hmem x)
  have hb : IsSmoothMap (openManifold S V hV) LU b :=
    smooth_chartCoord U.val c hc (fun x : V => f (s x))
      (smooth_comp (f := s) (g := f) hs hsm) hmem
  exact (Spin.Lines.circleOverlapSmooth S LU hLU V hV b).mpr hb

private def frameLiftOfJoint
    {product : JointTargetBundleType.{u}} {hn : 2 ≤ n} {e : FrameIdentification n}
    {B : SmoothPrincipalBundle S LH HH P}
    (D : SmoothJointStructure (Q := Q) product hn e B LG GG U) :
    SmoothStructure hn e B LG GG Q := by
  let A := D.marking
  have hp (q : Q) : B.proj (A.mark q).val.1 = A.bundle.proj q :=
    ((product _ _).property.1 _).symm.trans (A.over_base q)
  have he (q : Q) (g : SpinCGroup.{u} n) :
      (A.mark (A.bundle.action.act q g)).val.1 =
        B.action.act (A.mark q).val.1 (frameProjection hn e g) :=
    congrArg Prod.fst ((congrArg Subtype.val (A.equivariant q g)).trans
      ((product _ _).property.2 _ _))
  have h_eq : A.bundle = D.bundle.toPrincipalBundle := D.underlying
  refine ⟨D.bundle, D.smooth_frame_character, fun q => (A.mark q).val.1,
    continuous_fst.comp (continuous_subtype_val.comp A.continuous_mark),
    D.smooth_frame_mark, ?_, ?_⟩
  · rw [← h_eq]; exact hp
  · rw [← h_eq]; exact he

private theorem jointToDeterminant
    (hLU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    {product : JointTargetBundleType.{u}} {hn : 2 ≤ n} {e : FrameIdentification n}
    {B : SmoothPrincipalBundle S LH HH P}
    (D : SmoothJointStructure (Q := Q) product hn e B LG GG U) :
    Nonempty (SmoothPrescribedDeterminant (Q := Q) hn e B LG GG L) := by
  let lift := frameLiftOfJoint U D
  let T := Spin.SpinCLift.smoothDeterminantLine D.bundle LU hLU D.smooth_determinant_character
  let A := D.marking
  letI := (frameCore (liftTransitions L.toUnitTransitions)).toTopologicalSpace
  have hcont : Continuous (fun q => (A.mark q).val) :=
    continuous_subtype_val.comp A.continuous_mark
  let f : C(Q, (frameCore (liftTransitions L.toUnitTransitions)).TotalSpace) :=
    ⟨fun q => (A.mark q).val.2, continuous_snd.comp hcont⟩
  have h_eq : A.bundle = D.bundle.toPrincipalBundle := D.underlying
  have hp (q : Q) : U.val.proj (f q) = D.bundle.proj q := by
    change U.val.proj (A.mark q).val.2 = D.bundle.proj q
    rw [← (A.mark q).property]
    exact (((product _ _).property.1 _).symm.trans (A.over_base q)).trans
      (congrArg (fun b => b.proj q) h_eq)
  have he (q : Q) (g : SpinCGroup.{u} n) :
      f (D.bundle.action.act q g) = U.val.action.act (f q) (determinantCharacter n g) := by
    rw [← h_eq]
    exact congrArg Prod.snd ((congrArg Subtype.val (A.equivariant q g)).trans
      ((product _ _).property.2 _ _))
  obtain ⟨i⟩ := smoothIsoOfUnitProjection U hLU D.bundle T.property f D.smooth_unit_mark hp he
  exact ⟨⟨lift, T.val, T.property, i⟩⟩

open private coord_change coord_act
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DeterminantObstruction

private theorem smoothUnitProjectionOfIso
    (hLU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (B : SmoothPrincipalBundle S LG GG Q)
    (hχ : IsSmoothMap LG LU (determinantCharacter n))
    {T : SmoothHermitianLine S (↥B.charts)}
    (hT : DeterminantPresentation B.toPrincipalBundle T.toUnitTransitions)
    (a : SmoothUnitaryIso T L) :
    ∃ f : C(Q, (frameCore (liftTransitions L.toUnitTransitions)).TotalSpace),
      IsSmoothMap B.totalManifold U.val.totalManifold f ∧
      (∀ q, U.val.proj (f q) = B.proj q) ∧
      (∀ q g, f (B.action.act q g) = U.val.action.act (f q) (determinantCharacter n g)) := by
  let F : UnitFrameBundle L.toUnitTransitions := ⟨U.val.toPrincipalBundle, U.property⟩
  let c := lineCharts F
  let W (i : ↥B.charts) (j : J) := i.val.baseSet ∩ (c.val j).baseSet
  let V (p : ↥B.charts × J) := B.proj ⁻¹' W p.1 p.2
  have hW (i : ↥B.charts) (j : J) : IsOpen (W i j) :=
    i.val.isOpen_baseSet.inter (c.val j).isOpen_baseSet
  have hV (p : ↥B.charts × J) : IsOpen (V p) :=
    (hW p.1 p.2).preimage B.continuous_proj
  let localMap (i : ↥B.charts) (j : J) (q : V (i, j)) :=
    U.val.action.act (Specs.Geo0702.Core.Principal.PrincipalChart.section (c.val j) ⟨B.proj q.val, q.property.2⟩)
      (ULift.up (a.scalar j i ⟨B.proj q.val,
        (congrFun hT.1 i).symm ▸ q.property.1, (c.property.1 j) ▸ q.property.2⟩) *
        determinantCharacter n (coord i.val q.val q.property.1))
  have hlocal (i : ↥B.charts) (j : J) :
      IsSmoothMap (openManifold B.totalManifold (V (i,j)) (hV (i,j)))
        U.val.totalManifold (localMap i j) := by
    let Z := T.baseSet i ∩ L.baseSet j
    have hZ : IsOpen Z := (T.isOpen_baseSet i).inter (L.isOpen_baseSet j)
    have hscalar : IsSmoothMap (openManifold S Z hZ) LU (fun x => ULift.up (a.scalar j i x)) :=
      (Spin.Lines.circleOverlapSmooth S LU hLU Z hZ _).mp (a.smooth_scalar j i)
    have hinc : IsSmoothMap (openManifold B.totalManifold (V (i,j)) (hV (i,j)))
        B.totalManifold Subtype.val :=
      (SmoothManifolds.exists_openSubset_smoothManifold B.totalManifold _ _).choose_spec.2.2
    have hp := smooth_comp hinc B.smooth_proj
    have hbase := smooth_to_open hZ (fun q : V (i,j) => B.proj q.val) hp (fun q =>
      ⟨(congrFun hT.1 i).symm ▸ q.property.1, c.property.1 j ▸ q.property.2⟩)
    let base (q : V (i,j)) : W i j := ⟨B.proj q.val, q.property⟩
    have hbase' : IsSmoothMap _ (openManifold S (W i j) (hW i j)) base :=
      smooth_to_open (hW i j) (fun q : V (i,j) => B.proj q.val) hp (fun q => q.property)
    have hs := smooth_section_on U.val (c.val j) (lineChart_mem U j) (hW i j)
      (fun _ h => h.2)
    have hcoord := smooth_chartCoord B i.val i.property Subtype.val hinc (fun q => q.property.1)
    exact smooth_act U.val _ _ (smooth_comp (f := base) (g := fun x =>
      Specs.Geo0702.Core.Principal.PrincipalChart.section (c.val j) ⟨x.val, x.property.2⟩) hbase' hs)
      (smooth_mul (H := UU) _ _ (smooth_comp hbase hscalar) (smooth_comp hcoord hχ))
  have projects (i : ↥B.charts) (j : J) (q : V (i,j)) :
      U.val.proj (localMap i j q) = B.proj q.val :=
    (U.val.proj_act _ _).trans (Specs.Geo0702.Core.Principal.PrincipalChart.section_proj (c.val j) _)
  have agree (i i' : ↥B.charts) (j j' : J) (q : Q) (hq : q ∈ V (i,j)) (hq' : q ∈ V (i',j')) :
      localMap i j ⟨q, hq⟩ = localMap i' j' ⟨q, hq'⟩ := by
    have hscalar := a.compatible i i' j j' (B.proj q)
      ((congrFun hT.1 i).symm ▸ hq.1) ((congrFun hT.1 i').symm ▸ hq'.1)
      ((c.property.1 j) ▸ hq.2) ((c.property.1 j') ▸ hq'.2)
    rw [hT.2.1 i i' _ hq.1 hq'.1] at hscalar
    have hscalar' := congrArg (ULift.up : Circle → UnitGroup.{u}) hscalar
    change _ * determinantCharacter n (i.val.transition i'.val ⟨_, hq.1, hq'.1⟩) =
      ULift.up (L.toUnitTransitions.g j j' (B.proj q)) * _ at hscalar'
    erw [← c.property.2 j j' (B.proj q) hq.2 hq'.2] at hscalar'
    dsimp only [localMap]
    erw [Geo0702.sectionTransition F.val (c.val j) (c.val j')
      ⟨B.proj q, hq.2, hq'.2⟩, U.val.action.act_mul, coord_change i.val i'.val q hq.1 hq'.1,
      map_mul, ← mul_assoc, hscalar', mul_assoc]
    rfl
  have equiv (i : ↥B.charts) (j : J) (q : V (i,j)) (g : SpinCGroup.{u} n) :
      localMap i j ⟨B.action.act q.val g, by
        change B.proj (B.action.act q.val g) ∈ W i j
        rw [B.proj_act]
        exact q.property⟩ =
        U.val.action.act (localMap i j q) (determinantCharacter n g) := by
    dsimp only [localMap]
    have hproj := B.proj_act q.val g
    have hx : (⟨B.proj (B.action.act q.val g), hproj ▸ q.property.2⟩ : (c.val j).baseSet) =
        ⟨B.proj q.val, q.property.2⟩ := Subtype.ext hproj
    have hx' : (⟨B.proj (B.action.act q.val g), by
      rw [hproj]
      exact ⟨(congrFun hT.1 i).symm ▸ q.property.1,
        (c.property.1 j) ▸ q.property.2⟩⟩ : ↥(T.toUnitTransitions.baseSet i ∩ L.toUnitTransitions.baseSet j)) =
      ⟨B.proj q.val, (congrFun hT.1 i).symm ▸ q.property.1,
        (c.property.1 j) ▸ q.property.2⟩ := Subtype.ext hproj
    rw [hx, hx', coord_act i.val _ q.property.1, U.val.action.act_mul, map_mul, mul_assoc]
  have covers (q : Q) : ∃ p : (↥B.charts × J), q ∈ V p := by
    obtain ⟨i, hi, hq⟩ := B.covers (B.proj q)
    obtain ⟨j, hj⟩ := L.covers (B.proj q)
    exact ⟨(⟨i, hi⟩, j), hq, (c.property.1 j).symm ▸ hj⟩
  let f (q : Q) := localMap (covers q).choose.1 (covers q).choose.2 ⟨q, (covers q).choose_spec⟩
  have eqLocal (i : ↥B.charts) (j : J) (q : V (i,j)) : f q.val = localMap i j q :=
    agree _ i _ j _ (covers q.val).choose_spec q.property
  have hf : IsSmoothMap B.totalManifold U.val.totalManifold f := by
    apply smooth_of_restrictions V hV covers
    rintro ⟨i,j⟩
    rw [show (fun q : V (i,j) => f q.val) = localMap i j from funext (eqLocal i j)]
    exact hlocal i j
  refine ⟨⟨f, continuous_iff_continuousAt.mpr (fun q => (hf q).1)⟩, hf, ?_, ?_⟩
  · intro q
    exact projects _ _ ⟨q, (covers q).choose_spec⟩
  · intro q g
    obtain ⟨⟨i, j⟩, hq⟩ := covers q
    have hq' : B.action.act q g ∈ V (i,j) := by
      change B.proj (B.action.act q g) ∈ W i j
      rw [B.proj_act]
      exact hq
    change f (B.action.act q g) = U.val.action.act (f q) (determinantCharacter n g)
    exact (eqLocal i j ⟨B.action.act q g, hq'⟩).trans
      ((equiv i j ⟨q, hq⟩ g).trans
        (congrArg (fun p => U.val.action.act p (determinantCharacter n g))
          (eqLocal i j ⟨q, hq⟩).symm))

private theorem determinantToJoint
    (hLU : LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (hχ : IsSmoothMap LG LU (determinantCharacter n))
    (product : JointTargetBundleType.{u}) {hn : 2 ≤ n} {e : FrameIdentification n}
    {B : SmoothPrincipalBundle S LH HH P}
    (D : SmoothPrescribedDeterminant (Q := Q) hn e B LG GG L) :
    Nonempty (SmoothJointStructure (Q := Q) product hn e B LG GG U) := by
  obtain ⟨f, hsm, hf, he⟩ :=
    smoothUnitProjectionOfIso U hLU D.lift.bundle hχ D.determinant_formula D.identify
  let F := U.val.toPrincipalBundle
  let j (q : Q) : JointTarget B.toPrincipalBundle F :=
    ⟨(D.lift.mark q, f q), (D.lift.over_base q).trans (hf q).symm⟩
  let A : JointStructure product hn e B.toPrincipalBundle
      (L := L.toUnitTransitions) ⟨F, U.property⟩ Q :=
    { bundle := D.lift.bundle.toPrincipalBundle
      continuous_hom := SpinCLift.continuous_jointProjection hn e
      mark := j
      continuous_mark := (D.lift.continuous_mark.prodMk f.continuous).subtype_mk _
      over_base := fun q => ((product _ _).property.1 _).trans (D.lift.over_base q)
      equivariant := fun q g => Subtype.ext
        ((Prod.ext (D.lift.equivariant q g) (he q g)).trans ((product _ _).property.2 _ _).symm) }
  exact ⟨⟨D.lift.bundle, A, rfl, D.lift.smooth_hom, hχ, D.lift.smooth_mark, hsm⟩⟩

theorem markingEquivalence : MarkingEquivalence.{u} := by
  intro n m a Y P Q J _ _ _ S LG LH LU GG HH UU hn e B L U product hLU hχ
  constructor
  · rintro ⟨D⟩
    exact jointToDeterminant U hLU D
  · rintro ⟨D⟩
    exact determinantToJoint U hLU hχ product D

end Markings

section JointTarget

open private jointChart from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCLift
open private inducedCocycle induced_transition from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {G H Y P D : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace D]
  {m d r : ℕ} {a : ModelKind} {S : SmoothManifold m a Y}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}

private theorem smoothProductTarget
    (B : SmoothPrincipalBundle S LG GG P) (C : SmoothPrincipalBundle S LH HH D)
    (Z : PrincipalProduct (c := .euclidean) LG LH) (KK : LieGroupStructure Z.manifold) :
    ∃ (E : Type u) (t : TopologicalSpace E), letI := t
      ∃ (A : SmoothPrincipalBundle S Z.manifold KK E)
        (φ : PrincipalIso A.toPrincipalBundle
          (SpinCLift.jointTargetBundle B.toPrincipalBundle C.toPrincipalBundle).val),
        IsSmoothMap A.totalManifold B.totalManifold (fun q => (φ.toHomeomorph q).val.1) ∧
        IsSmoothMap A.totalManifold C.totalManifold (fun q => (φ.toHomeomorph q).val.2) := by
  let I := ↥B.charts × ↥C.charts
  let V : Cover I Y := {
    U := fun i => i.1.val.baseSet ∩ i.2.val.baseSet
    isOpen_U := fun i => i.1.val.isOpen_baseSet.inter i.2.val.isOpen_baseSet
    covers := fun x => by
      obtain ⟨b, hb, hx⟩ := B.covers x
      obtain ⟨c, hc, hy⟩ := C.covers x
      exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), hx, hy⟩ }
  let P₀ := (SpinCLift.jointTargetBundle B.toPrincipalBundle C.toPrincipalBundle).val
  let F : Charts V P₀ := {
    chart := fun i => jointChart B.toPrincipalBundle C.toPrincipalBundle i.1.val i.2.val
    mem_charts := fun i => ⟨i.1.val, i.1.property, i.2.val, i.2.property, rfl⟩
    baseSet_eq := fun _ => rfl }
  let k := inducedCocycle F
  have hk : F.Realizes k := induced_transition F
  have hs₁ (i : I) :
      IsSmoothMap (openManifold S (V.U i) (V.isOpen_U i)) B.totalManifold
        (fun x => (F.point i x 1).val.1) :=
    smooth_section_on B i.1.val i.1.property (V.isOpen_U i) (fun _ h => h.1)
  have hs₂ (i : I) :
      IsSmoothMap (openManifold S (V.U i) (V.isOpen_U i)) C.totalManifold
        (fun x => (F.point i x 1).val.2) :=
    smooth_section_on C i.2.val i.2.property (V.isOpen_U i) (fun _ h => h.2)
  have hks : k.IsSmooth S Z.manifold := by
    intro i j
    let W := V.U i ∩ V.U j
    have hW : IsOpen W := (V.isOpen_U i).inter (V.isOpen_U j)
    have hWinc : IsSmoothMap (openManifold S W hW) S Subtype.val :=
      (SmoothManifolds.exists_openSubset_smoothManifold S W hW).choose_spec.2.2
    let x (z : W) : V.U j := ⟨z.val, z.property.2⟩
    have hx : IsSmoothMap (openManifold S W hW) (openManifold S (V.U j) (V.isOpen_U j)) x :=
      smooth_to_open (V.isOpen_U j) (Subtype.val : W → Y) hWinc
      (fun z => z.property.2)
    have hproj (z : W) : B.proj (F.point j (x z) 1).val.1 = z.val :=
      F.proj_point j (x z) 1
    have hproj' (z : W) : C.proj (F.point j (x z) 1).val.2 = z.val :=
      (F.point j (x z) 1).property.symm.trans (hproj z)
    have h₁ := smooth_chartCoord B i.1.val i.1.property
      (fun z : W => (F.point j (x z) 1).val.1)
      (smooth_comp (f := x) (g := fun z => (F.point j z 1).val.1) hx (hs₁ j)) (fun z => by rw [hproj z]; exact z.property.1.1)
    have h₂ := smooth_chartCoord C i.2.val i.2.property
      (fun z : W => (F.point j (x z) 1).val.2)
      (smooth_comp (f := x) (g := fun z => (F.point j z 1).val.2) hx (hs₂ j)) (fun z => by rw [hproj' z]; exact z.property.1.2)
    exact smooth_pair Z _ _ h₁ h₂
  obtain ⟨E, t, A, Ac, hAc⟩ := Geo0702.PrincipalGluing.smoothGluing KK k hks
  letI := t
  obtain ⟨φ, hφ⟩ := (Geo0702.PrincipalGluing.changeOfSections Ac F k k hAc hk
    (fun _ _ => 1)).mp ⟨fun _ => continuous_const, by
      intro i j x hi hj
      rw [one_mul, mul_one]⟩
  let f (q : E) := (φ.toHomeomorph q).val.1
  let g (q : E) := (φ.toHomeomorph q).val.2
  have hsec (i : I) : IsSmoothMap (openManifold S (V.U i) (V.isOpen_U i))
      A.totalManifold (fun x => Ac.point i x 1) := by
    have hs := smooth_section_on A (Ac.chart i) (Ac.mem_charts i)
      (V.isOpen_U i) (fun _ h => Ac.baseSet_eq i ▸ h)
    exact hs
  refine ⟨E, t, A, φ, ?_, ?_⟩
  · apply smooth_equivariant_of_sections A B (MonoidHom.fst G H)
      (differential_product LG LH Z.coordinates Z.manifold Z.atlas_eq).1 f
    · intro q g
      exact congrArg (fun z : SpinCLift.JointTarget B.toPrincipalBundle C.toPrincipalBundle => z.val.1) (φ.equivariant q g)
    · intro y
      obtain ⟨i, hi⟩ := V.covers y
      refine ⟨V.U i, V.isOpen_U i, (fun x => Ac.point i x 1), hi,
        fun x => Ac.proj_point i x 1, hsec i, ?_⟩
      have eq : (f ∘ fun x => Ac.point i x 1) = fun x => (F.point i x 1).val.1 := by
        funext x
        exact congrArg (fun z : SpinCLift.JointTarget B.toPrincipalBundle C.toPrincipalBundle => z.val.1) (by simpa only [one_mul] using hφ i x 1)
      rw [eq]
      exact hs₁ i
  · apply smooth_equivariant_of_sections A C (MonoidHom.snd G H)
      (differential_product LG LH Z.coordinates Z.manifold Z.atlas_eq).2.1 g
    · intro q g
      exact congrArg (fun z : SpinCLift.JointTarget B.toPrincipalBundle C.toPrincipalBundle => z.val.2) (φ.equivariant q g)
    · intro y
      obtain ⟨i, hi⟩ := V.covers y
      refine ⟨V.U i, V.isOpen_U i, (fun x => Ac.point i x 1), hi,
        fun x => Ac.proj_point i x 1, hsec i, ?_⟩
      have eq : (g ∘ fun x => Ac.point i x 1) = fun x => (F.point i x 1).val.2 := by
        funext x
        exact congrArg (fun z : SpinCLift.JointTarget B.toPrincipalBundle C.toPrincipalBundle => z.val.2) (by simpa only [one_mul] using hφ i x 1)
      rw [eq]
      exact hs₂ i

end JointTarget

open private isoSymm from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport

theorem criterion : Criterion.{u} := by
  intro m M _ S g
  letI := (tangentRealization S).space.topology
  intro o B LH HH F C LG GG K J L c hc
  letI := F.topology
  have htop := topologicalCriterion S g o B F C L.toUnitTransitions c hc
  constructor
  · rintro ⟨Q, t, ⟨D⟩⟩
    letI := t
    exact htop.mp ⟨Q, t, ⟨D.lift.toMarkedLift, D.determinant.toUnitTransitions,
      D.determinant_formula, D.identify.toUnitaryIso⟩⟩
  · intro hw
    let e := Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C
    obtain ⟨Q, t, hQ⟩ := htop.mpr hw
    letI := t
    let U := SpinCLift.smoothUnitFrameBundle L K.unitManifold K.unitGroup K.unitAtlas
    let E : UnitFrameBundle L.toUnitTransitions := ⟨U.val.toPrincipalBundle, U.property⟩
    let product : JointTargetBundleType.{u} := SpinCLift.jointTargetBundle
    obtain ⟨A⟩ := (DeterminantObstruction.markingEquivalence C.rank e
      F.bundle.toPrincipalBundle L.toUnitTransitions E product).mpr hQ
    obtain ⟨X, tX, P, φ, h₁, h₂⟩ :=
      smoothProductTarget F.bundle U.val K.product K.productGroup
    letI := tX
    let A' := changeMarking A (isoSymm φ)
    obtain ⟨cover⟩ := DeterminantObstruction.jointCover.{u} C.rank e
    obtain ⟨R, tR, D, _⟩ :=
      SmoothCoverLift.smoothModel K.smooth K.localInverse cover.evenlyCovered A'
    letI := tR
    have hp := differential_product LH K.unitManifold K.product.coordinates K.product.manifold
      K.product.atlas_eq
    let M' : SmoothJointStructure (Q := R) product C.rank e
        F.bundle LG GG U :=
      ⟨D.bundle, changeMarking D.toMarkedLift φ, rfl,
        smooth_comp (f := jointProjection C.rank e) (g := Prod.fst) K.smooth hp.1,
        smooth_comp (f := jointProjection C.rank e) (g := Prod.snd) K.smooth hp.2.1,
        smooth_comp (f := D.mark) (g := fun x => (φ.toHomeomorph x).val.1) D.smooth_mark h₁,
        smooth_comp (f := D.mark) (g := fun x => (φ.toHomeomorph x).val.2) D.smooth_mark h₂⟩
    exact ⟨R, tR, jointToDeterminant U K.unitAtlas M'⟩

theorem canonicalCriterion_of_atlas (atlas : CanonicalAtlas.{u}) : CanonicalCriterion.{u} := by
  intro m M _ S g
  letI := (tangentRealization S).space.topology
  intro o B LH HH F C K hdown hup J L c hc
  letI := F.topology
  constructor
  · rintro ⟨LG, GG, K', Q, t, h⟩
    exact (criterion S g o B F C GG K' L c hc).mp ⟨Q, t, h⟩
  · intro h
    obtain ⟨LG, ⟨GG, K'⟩⟩ := atlas C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) K LH hdown hup
    obtain ⟨Q, t, ht⟩ := (criterion S g o B F C GG K' L c hc).mpr h
    exact ⟨LG, GG, K', Q, t, ht⟩

section CircleAtlas

open Filter Topology
open scoped ContDiff
open _root_.SmoothManifolds.ModelData
open Specs.Geo0702.Spin.SpinCLift (UnitGroup)
open Specs.Geo0702.Spin.Lines (circleFrameAtlas)
open private circleFrameAtlas_compatible circleFrameChart_extensions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines

private theorem circleChart_smooth
    {X : Type u} [TopologicalSpace X] {k : ℕ} {a : ModelKind}
    (S : SmoothManifold k a X) (T : SmoothManifold 1 .euclidean UnitGroup.{u})
    (hT : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas)
    (f : X → UnitGroup.{u}) (hf : Continuous f)
    (h : ∀ x, ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
      ∃ F : Euclidean k → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
        (fun y => F (c y).val) =ᶠ[𝓝 x] (fun y => (f y).down.val)) :
    IsSmoothMap S T f := by
  intro x
  obtain ⟨c, hc, hcx, F, hF, he⟩ := h x
  obtain ⟨d, hd, hdx⟩ := circleFrameAtlas_compatible.1 (f x)
  obtain ⟨V, hV, hin, enc, henc, heq⟩ := (circleFrameChart_extensions d hd).1
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 _ x).mpr
    ⟨hf.continuousAt, c, hc, d,
      hT ▸ SmoothManifolds.subset_maximalExtension circleFrameAtlas_compatible hd,
      hcx, hdx, F ⁻¹' V, hV.preimage hF.continuous, ?_,
      enc ∘ F, henc.comp hF.contDiffOn (fun _ hy => hy), ?_⟩
  · change F (c x).val ∈ V
    rw [he.eq_of_nhds]
    exact hin _ hdx
  · filter_upwards [he, hf.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hdx)] with y hy hyd
    exact (congrArg enc hy).trans (heq _ hyd)

private def circleLieGroup (T : SmoothManifold 1 .euclidean UnitGroup.{u})
    (hT : T.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas) :
    LieGroupStructure T := by
  let K : ProductCoordinates 1 .euclidean 1 .euclidean .euclidean :=
    (SmoothManifolds.exists_productCoordinates (Or.inl rfl)).some
  let W := principalProduct T T K
  have hc (c : ModelChart 1 .euclidean UnitGroup.{u}) (hm : c ∈ circleFrameAtlas) :
      c ∈ T.smoothStructure.val :=
    hT ▸ SmoothManifolds.subset_maximalExtension circleFrameAtlas_compatible hm
  refine ⟨K, W.manifold, W.atlas_eq, ?_, ?_⟩
  · apply circleChart_smooth W.manifold T hT _ continuous_mul
    intro x
    obtain ⟨c, hcm, hcx⟩ := circleFrameAtlas_compatible.1 x.1
    obtain ⟨d, hdm, hdx⟩ := circleFrameAtlas_compatible.1 x.2
    obtain ⟨F, hF, hFe⟩ := (circleFrameChart_extensions c hcm).2
    obtain ⟨J, hJ, hJe⟩ := (circleFrameChart_extensions d hdm).2
    let C := productChart K c d
    have hC : C ∈ W.manifold.smoothStructure.val := by
      rw [W.atlas_eq]
      apply SmoothManifolds.subset_maximalExtension
        (SmoothManifolds.productAtlas_isContDiffAtlas K (⊤ : ℕ∞) _ _
          T.smoothStructure.property.1 T.smoothStructure.property.1)
      exact ⟨c, hc c hcm, d, hc d hdm, rfl⟩
    let L := K.linearEquiv.symm
    have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun v => F (L v).1) :=
      hF.comp (contDiff_fst.comp L.contDiff)
    have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun v => J (L v).2) :=
      hJ.comp (contDiff_snd.comp L.contDiff)
    have hCx : x ∈ C.source := by
      rw [show C = productChart K c d from rfl, _root_.SmoothManifolds.productChart_source]
      exact ⟨hcx, hdx⟩
    refine ⟨C, hC, hCx, fun v => F (L v).1 * J (L v).2, h₁.mul h₂, ?_⟩
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcx),
      continuous_snd.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hdx)] with y hy hy'
    have heq : L (C y).val = ((c y.1).val, (d y.2).val) := K.linearEquiv.symm_apply_apply _
    change F (L (C y).val).1 * J (L (C y).val).2 = _
    rw [heq, hFe _ hy, hJe _ hy']
    rfl
  · apply circleChart_smooth T T hT _ continuous_inv
    intro x
    obtain ⟨c, hcm, hcx⟩ := circleFrameAtlas_compatible.1 x
    obtain ⟨F, hF, hFe⟩ := (circleFrameChart_extensions c hcm).2
    refine ⟨c, hc c hcm, hcx, Complex.conjCLE ∘ F, Complex.conjCLE.contDiff.comp hF, ?_⟩
    filter_upwards [c.open_source.mem_nhds hcx] with y hy
    change Complex.conjCLE (F (c y).val) = ((y⁻¹ : UnitGroup.{u}).down : ℂ)
    rw [hFe _ hy]
    exact (Complex.inv_eq_conj (Circle.norm_coe y.down)).symm

end CircleAtlas

section CoverAtlas

open _root_.SmoothManifolds.ModelData
open Filter Topology
open scoped ContDiff

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]
  {k : ℕ} (T : SmoothManifold k .euclidean Z) {p : X → Z} (hp : IsLocalHomeomorph p)

private def baseChart (z : Z) : ModelChart k .euclidean Z :=
  (T.smoothStructure.property.1.1 z).choose

private theorem baseChart_mem (z : Z) : baseChart T z ∈ T.smoothStructure.val :=
  (T.smoothStructure.property.1.1 z).choose_spec.1

private theorem baseChart_source (z : Z) : z ∈ (baseChart T z).source :=
  (T.smoothStructure.property.1.1 z).choose_spec.2

private def coveringChart (x : X) : ModelChart k .euclidean X :=
  (hp.localInverseAt x).symm.trans (baseChart T (p x))

private theorem coveringChart_source (x : X) : x ∈ (coveringChart T hp x).source := by
  refine ⟨hp.self_mem_localInverseAt_target, ?_⟩
  change (hp.localInverseAt x).symm x ∈ (baseChart T (p x)).source
  rw [hp.localInverseAt_symm]
  exact baseChart_source T _

private theorem coveringChart_apply (x y : X) :
    coveringChart T hp x y = baseChart T (p x) (p y) := by
  change baseChart T (p x) ((hp.localInverseAt x).symm y) = _
  rw [hp.localInverseAt_symm]

private theorem coveringChart_target {x : X} {u : ModelSpace k .euclidean}
    (h : u ∈ (coveringChart T hp x).target) :
    u ∈ (baseChart T (p x)).target ∧
      p ((coveringChart T hp x).symm u) = (baseChart T (p x)).symm u :=
  ⟨h.1, hp.apply_localInverseAt_of_mem h.2⟩

private theorem coveringAtlas : IsContDiffAtlas (⊤ : ℕ∞) (range (coveringChart T hp)) := by
  refine ⟨fun x => ⟨_, mem_range_self x, coveringChart_source T hp x⟩, ?_⟩
  have h (x y : X) : ContDiffOnModel (⊤ : ℕ∞)
      ((coveringChart T hp x).symm.trans (coveringChart T hp y))
      ((coveringChart T hp x).symm.trans (coveringChart T hp y)).source := by
    have ht := (T.smoothStructure.property.1.2 _ (baseChart_mem T (p x)) _
      (baseChart_mem T (p y))).1
    have hrestrict (z : ModelSpace k .euclidean)
        (hz : z ∈ ((coveringChart T hp x).symm.trans (coveringChart T hp y)).source) :
        z ∈ ((baseChart T (p x)).symm.trans (baseChart T (p y))).source := by
      have hz' := coveringChart_target T hp hz.1
      refine ⟨hz'.1, ?_⟩
      change (baseChart T (p x)).symm z ∈ (baseChart T (p y)).source
      rw [← hz'.2]
      have hmem := hz.2.2
      change (hp.localInverseAt y).symm ((coveringChart T hp x).symm z) ∈
        (baseChart T (p y)).source at hmem
      rwa [hp.localInverseAt_symm] at hmem
    intro z hz
    obtain ⟨V, hv, hzv, F, hF, he⟩ := ht _ (hrestrict z hz)
    refine ⟨V, hv, hzv, F, hF, fun w hw hwv => (he w (hrestrict w hw) hwv).trans ?_⟩
    change (baseChart T (p y) ((baseChart T (p x)).symm w)).val =
      (coveringChart T hp y ((coveringChart T hp x).symm w)).val
    rw [coveringChart_apply T hp y, (coveringChart_target T hp hw.1).2]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  refine ⟨h x y, ?_⟩
  change ContDiffOnModel (⊤ : ℕ∞)
    ((coveringChart T hp y).symm.trans (coveringChart T hp x))
    ((coveringChart T hp y).symm.trans (coveringChart T hp x)).source
  exact h y x

private def coverManifold [T2Space X] [SecondCountableTopology X] :
    SmoothManifold k .euclidean X :=
  ⟨⟨inferInstance, inferInstance, _, (coveringAtlas T hp).1⟩,
    ⟨_, SmoothManifolds.maximalExtension_isMaximal (coveringAtlas T hp)⟩⟩

private theorem coveringChart_mem [T2Space X] [SecondCountableTopology X] (x : X) :
    coveringChart T hp x ∈ (coverManifold T hp).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (coveringAtlas T hp) (mem_range_self x)

private theorem coverMap_smooth [T2Space X] [SecondCountableTopology X] :
    IsSmoothMap (coverManifold T hp) T p := by
  intro x
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    (coverManifold T hp).smoothStructure.property.1 T.smoothStructure.property.1 _ x).mpr
    ⟨hp.continuous.continuousAt, coveringChart T hp x, coveringChart_mem T hp x,
      baseChart T (p x), baseChart_mem T (p x), coveringChart_source T hp x,
      baseChart_source T (p x), ?_⟩
  exact ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn,
    Eventually.of_forall fun y => congrArg Subtype.val (coveringChart_apply T hp x y)⟩

private theorem coverMap_inverse [T2Space X] [SecondCountableTopology X] :
    Specs.Geo0702.Spin.CoverLift.SmoothLocalInverse (coverManifold T hp) T p := by
  intro x
  let c := baseChart T (p x)
  let D := coveringChart T hp x
  let e := D.trans c.symm
  have hsrc : x ∈ e.source := ⟨coveringChart_source T hp x, (coveringChart_source T hp x).2 |> c.map_source⟩
  have he : EqOn e p e.source := by
    intro y hy
    change c.symm (D y) = p y
    rw [coveringChart_apply T hp x y]
    have hcy := hy.1.2
    change (hp.localInverseAt x).symm y ∈ c.source at hcy
    rw [hp.localInverseAt_symm] at hcy
    exact c.left_inv hcy
  refine ⟨e, hsrc, he, ?_⟩
  intro z hz
  refine (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    T.smoothStructure.property.1 (coverManifold T hp).smoothStructure.property.1 _ z).mpr
    ⟨e.continuousAt_symm hz, c, baseChart_mem T (p x), D, coveringChart_mem T hp x,
      hz.1, (e.map_target hz).1, ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ _, id, contDiff_id.contDiffOn, ?_⟩
  filter_upwards [e.open_target.mem_nhds hz] with y hy
  change (c y).val = (D (D.symm (c y))).val
  have hy' : c y ∈ D.target := hy.2
  exact (congrArg Subtype.val (D.right_inv hy')).symm

end CoverAtlas

open private lieGroup_topological from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private smooth_of_local_inverse from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CoverLift

section GroupAtlas

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {d r : ℕ} {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}

/-- The product multiplication and inversion are smooth in product coordinates. -/
private def productLieGroup
    (GG : LieGroupStructure LG) (HH : LieGroupStructure LH)
    (Z : PrincipalProduct (c := .euclidean) LG LH) : LieGroupStructure Z.manifold := by
  let W := principalProduct Z.manifold Z.manifold (c := .euclidean)
    (SmoothManifolds.exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let U : PrincipalProduct (c := .euclidean) LG LG :=
    ⟨GG.productCoordinates, GG.productManifold, GG.productAtlas⟩
  let V : PrincipalProduct (c := .euclidean) LH LH :=
    ⟨HH.productCoordinates, HH.productManifold, HH.productAtlas⟩
  have pZ := differential_product LG LH Z.coordinates Z.manifold Z.atlas_eq
  have pW := differential_product Z.manifold Z.manifold W.coordinates W.manifold W.atlas_eq
  refine ⟨W.coordinates, W.manifold, W.atlas_eq, ?_, ?_⟩
  · exact smooth_pair Z _ _
      (smooth_comp (smooth_pair U _ _ (smooth_comp pW.1 pZ.1)
        (smooth_comp pW.2.1 pZ.1)) GG.multiplication_smooth)
      (smooth_comp (smooth_pair V _ _ (smooth_comp pW.1 pZ.2.1)
        (smooth_comp pW.2.1 pZ.2.1)) HH.multiplication_smooth)
  · exact smooth_pair Z _ _ (smooth_comp pZ.1 GG.inversion_smooth)
      (smooth_comp pZ.2.1 HH.inversion_smooth)

private def coverLieGroup [IsTopologicalGroup G] (HH : LieGroupStructure LH)
    (κ : G →* H) (hκ : IsSmoothMap LG LH κ)
    (hk : Specs.Geo0702.Spin.CoverLift.SmoothLocalInverse LG LH κ) :
    LieGroupStructure LG := by
  let V := principalProduct LG LG (c := .euclidean)
    (SmoothManifolds.exists_productCoordinates (Or.inr (Or.inl rfl))).some
  let W : PrincipalProduct (c := .euclidean) LH LH :=
    ⟨HH.productCoordinates, HH.productManifold, HH.productAtlas⟩
  have pV := differential_product LG LG V.coordinates V.manifold V.atlas_eq
  refine ⟨V.coordinates, V.manifold, V.atlas_eq, ?_, ?_⟩
  · exact smooth_of_local_inverse hk continuous_mul
      (smooth_comp (smooth_pair W _ _ (smooth_comp pV.1 hκ) (smooth_comp pV.2.1 hκ))
        HH.multiplication_smooth) (fun x => map_mul κ x.1 x.2)
  · exact smooth_of_local_inverse hk continuous_inv (smooth_comp hκ HH.inversion_smooth)
      (map_inv κ)

end GroupAtlas

open private liftCayleyGroup from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private topology_instances from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.SpinCGroup

theorem canonicalAtlas : CanonicalAtlas.{u} := by
  intro n hn e K LH hdown hup
  let C := liftCayleyGroup.{u} K (fun _ _ => rfl)
  have h₁ : IsSmoothMap LH C.1 id :=
    by
      have h := _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
        K.manifold.smoothStructure.property.1.1 ULift.down ULift.up hdown C.2.property.2
      have he : (ULift.up ∘ ULift.down : FrameGroup.{u} n → FrameGroup.{u} n) = id :=
        funext (fun x => by cases x; rfl)
      rw [he] at h
      exact h
  have h₂ : IsSmoothMap C.1 LH id :=
    by
      have h := _root_.SmoothManifolds.manifoldContDiff_comp _ _ _ _
        K.manifold.smoothStructure.property.1.1 ULift.down ULift.up C.2.property.1 hup
      have he : (ULift.up ∘ ULift.down : FrameGroup.{u} n → FrameGroup.{u} n) = id :=
        funext (fun x => by cases x; rfl)
      rw [he] at h
      exact h
  let W := principalProduct LH LH (c := .euclidean)
    (SmoothManifolds.exists_productCoordinates (Or.inl rfl)).some
  let H := C.2.val
  let V : PrincipalProduct (c := .euclidean) C.1 C.1 :=
    ⟨H.productCoordinates, H.productManifold, H.productAtlas⟩
  have pW := differential_product LH LH W.coordinates W.manifold W.atlas_eq
  let HH : LieGroupStructure LH :=
    ⟨W.coordinates, W.manifold, W.atlas_eq,
      smooth_comp (g := id) (smooth_comp (smooth_pair V _ _ (smooth_comp pW.1 h₁)
        (smooth_comp pW.2.1 h₁)) H.multiplication_smooth) h₂,
      smooth_comp (g := id) (smooth_comp (f := id) h₁ H.inversion_smooth) h₂⟩
  obtain ⟨LU, _, hLU⟩ := Spin.Lines.circleFrameManifold.{u}
  let UU := circleLieGroup LU hLU
  let Z := principalProduct LH LU (c := .euclidean)
    (SmoothManifolds.exists_productCoordinates (Or.inl rfl)).some
  let KK := productLieGroup HH UU Z
  obtain ⟨cover⟩ := DeterminantObstruction.jointCover.{u} hn e
  let p := jointProjection.{u} hn e
  have hcover : IsCoveringMap p := fun x => (cover.evenlyCovered x).to_isEvenlyCovered_preimage
  have hloc := hcover.isLocalHomeomorph
  letI : T2Space (SpinCSpec.SpinC n) := (topology_instances hn).1
  letI : SecondCountableTopology (SpinCSpec.SpinC n) := (topology_instances hn).2.1
  letI : IsTopologicalGroup (SpinCSpec.SpinC n) := (topology_instances hn).2.2
  letI : T2Space (SpinCGroup.{u} n) := (Homeomorph.ulift : SpinCGroup.{u} n ≃ₜ _).symm.t2Space
  letI : SecondCountableTopology (SpinCGroup.{u} n) :=
    (Homeomorph.ulift : SpinCGroup.{u} n ≃ₜ _).secondCountableTopology
  let LG := coverManifold Z.manifold hloc
  have hs := coverMap_smooth Z.manifold hloc
  have hi := coverMap_inverse Z.manifold hloc
  exact ⟨LG, ⟨coverLieGroup KK p hs hi, ⟨LU, UU, hLU, Z, KK, hs, hi⟩⟩⟩

theorem canonicalCriterion : CanonicalCriterion.{u} :=
  canonicalCriterion_of_atlas canonicalAtlas

/-- The determinant of any smooth marked lift has the required mod-two class,
using its own Hermitian line and the normalized Chern class. -/
theorem existingDeterminant
    {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S)
    (o : TangentOrientation S)
    (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
    {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1)) .euclidean
      (FrameGroup.{u} (m + 1))}
    {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
    (C : SpinCover (m + 1)) {Q : Type u} [TopologicalSpace Q]
    {LG : SmoothManifold (SpinCSpec.Dim (m + 1)) .euclidean (SpinCGroup.{u} (m + 1))}
    {GG : LieGroupStructure LG}
    (c : LineClasses M → H2 M) (hc : IsClassification.{u,u} (X := TopCat.of M) c) :
    letI := F.topology
    ∀ (D : SmoothStructure C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C) F.bundle LG GG Q)
      (L : SmoothHermitianLine S (↥D.bundle.charts)),
      DeterminantPresentation D.bundle.toPrincipalBundle L.toUnitTransitions →
      rho₂ (TopCat.of M) (c (ofLine L.toUnitTransitions)) = w B.val 2 (by decide) C.rank := by
  intro D L hL
  letI := F.topology
  let L₀ := L.toUnitTransitions
  let i : UnitaryIso L₀ L₀ := {
    scalar := fun j i x => L₀.g j i x
    continuous_scalar := fun j i => continuousOn_iff_continuous_domRestrict.mp
      ((L₀.continuousOn_g j i).mono (fun _ h => ⟨h.2, h.1⟩))
    compatible := fun i i' j j' x hi hi' hj hj' =>
      (L₀.comp j i i' x hj hi hi').trans (L₀.comp j j' i' x hj hj' hi').symm }
  exact (topologicalCriterion S g o B F C L₀ c hc).mp
    ⟨Q, inferInstance, ⟨D.toMarkedLift, L₀, hL, i⟩⟩

end Geo0702.Spin.SmoothDeterminant
