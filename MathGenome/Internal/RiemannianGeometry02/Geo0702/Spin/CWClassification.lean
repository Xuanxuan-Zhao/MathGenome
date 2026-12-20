import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CWClassification
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03CWSpin
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TopologicalCriteria
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Geo0702.Spin.CWClassification

open Set CategoryTheory Opposite TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.LieBracketData
open P202.MetricData P202.ConnectionData
open P202Specs.CohomologyPairs (ordinaryCohomologyFunctor)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.CoverComplex.Spec (AbsolutePair intersection)
open Geo0702.Augmentation.Spec (GoodCover)
open Geo0702.DoubleObstruction.Spec
open Geo0702.Spin.Nerve (nerve vertexStar)
open Geo0702.SpinCoverSpec
open Geo0702.SpinStructureData (SpinCover)
open Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Geo0702.Bockstein.Spec (rho₂ beta)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.Lifts
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalCriteria
open Specs.Geo0702.Spin.CWClassification
open Specs.Geo0702.Spin.Lines (HermitianLine)
open Specs.Geo0702.Spin.Twisting (liftClass)
open Specs.Geo0702.Spin.SpinCLift (FrameGroup SpinCGroup frameProjection
  DeterminantPresentation determinantCharacter UnitaryIso)
open Specs.Geo0702.Spin.TopologicalCriteria (SpinCLift)
open Specs.Geo0702.Spin.LineBundles (pull)

open private intersectionContractible from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CWEquiv
open private isoTrans flattenPullback from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.FrameTransport
open private equivariant_bijective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.D03CWSpin
open private ofLine_unitary from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TopologicalCriteria

universe u

theorem existsNerveModel : NerveModel.{u} := CWEquiv.existsNerveModel

theorem spinClassification : SpinClassification.{u} := CWSpin.classification

private theorem locallyFiniteGoodCover {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S) :
    ∃ (I : Type u) (_ : LinearOrder I) (U : OpenCover (TopCat.of M) I),
      GoodCover U ∧ LocallyFinite U.sets := by
  classical
  obtain ⟨D, I, p, W, σ, ρ, _, _, hcov, hlf, hconv, _, _, _, _, hconnect, _, _⟩ :=
    Geo0702.exists_goodCover S g (fun _ : Unit => (univ : Set M)) (fun _ => isOpen_univ)
      (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(), mem_univ x⟩)
  let ord : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let U : OpenCover (TopCat.of M) I := ⟨W, fun i => (hconv i).1, iUnion_eq_univ_iff.mp hcov⟩
  refine ⟨I, ord, U, ?_, hlf⟩
  intro k t ht
  let s := Finset.univ.image t
  have he : intersection (P := AbsolutePair (TopCat.of M)) U t = ⋂ j ∈ s, W j := by
    ext x
    simp [intersection, s, U]
  rw [he] at ht ⊢
  exact intersectionContractible (hconnect s (t 0) (Finset.mem_image_of_mem t (Finset.mem_univ _))) ht

private theorem integralPullbackLeftInverse {M X : Type u} [TopologicalSpace M]
    [TopologicalSpace X] (f : C(M, X)) (h : C(X, M))
    (hh : (h.comp f).Homotopic (ContinuousMap.id M)) (k : ℤ) :
    Function.LeftInverse (Cohomology.Spec.pullback ℤ (TopCat.ofHom f) k)
      (Cohomology.Spec.pullback ℤ (TopCat.ofHom h) k) := by
  let T := ordinaryCohomologyFunctor ℤ ℤ k
  let F := TopCat.ofHom f
  let H := TopCat.ofHom h
  have e := (P202.CohomologyPairs.homotopy_invariant ℤ ℤ).1
    (show TopCat.Homotopy (F ≫ H) (𝟙 (TopCat.of M)) from Classical.choice hh) k
  change T.map (F ≫ H).op = T.map (𝟙 (TopCat.of M)).op at e
  rw [op_comp, T.map_comp, op_id, T.map_id] at e
  intro x
  exact congrArg (fun k : T.obj (op (TopCat.of M)) ⟶ T.obj (op (TopCat.of M)) => k x) e

section Comparison

variable {n : ℕ} {X Y P P' : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace P] [TopologicalSpace P'] {C : SpinCover n}
  {B : PrincipalBundle (FrameGroup.{u} n) Y P}
  {cX : LineClasses X → H2 X} {cY : LineClasses Y → H2 Y}

local notation "spinCProjection" =>
  frameProjection C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)

private theorem pullbackEquivariant [MetrizableSpace X] [MetrizableSpace Y]
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    (U : OpenCover (TopCat.of X) I) (V : OpenCover (TopCat.of Y) J)
    (hU : GoodCover U) (hUfin : LocallyFinite U.sets)
    (hV : GoodCover V) (hVfin : LocallyFinite V.sets)
    (hcX : IsClassification.{u,u} (X := TopCat.of X) cX)
    (hcY : IsClassification.{u,u} (X := TopCat.of Y) cY)
    (f : C(X, Y))
    (a : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B))
    (b : MulAction (Multiplicative (H2 X)) (SpinCClasses C (pullback B f f.continuous)))
    (ha : CircleActs C B cY a) (hb : CircleActs C (pullback B f f.continuous) cX b)
    (k : H2 Y) (x : SpinCClasses C B) :
    let H := MarkedIsoClass.pullback (κ := spinCProjection) (P₀ := B) f f.continuous
    H (a.smul (Multiplicative.ofAdd k) x) =
      b.smul (Multiplicative.ofAdd (Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2 k)) (H x) := by
  let H := MarkedIsoClass.pullback (κ := spinCProjection) (P₀ := B) f f.continuous
  have hn (x y : SpinCClasses C B) (e : a.smul (Multiplicative.ofAdd k) x = y) :
      b.smul (Multiplicative.ofAdd (Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2 k))
        (H x) = H y := by
    induction x using Quot.ind with
    | _ A =>
      induction y using Quot.ind with
      | _ A' =>
        letI := A.topology
        letI := A'.topology
        exact TopologicalCriteria.circlePullback C U V hU hUfin hV hVfin
          hcX hcY f a b ha hb k A.lift A'.lift e
  exact (hn x _ rfl).symm

private theorem markingEquivariant
    {B' : PrincipalBundle (FrameGroup.{u} n) Y P'} (j : PrincipalIso B B')
    (hcY : IsClassification.{u,u} (X := TopCat.of Y) cY)
    (a : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B))
    (b : MulAction (Multiplicative (H2 Y)) (SpinCClasses C B'))
    (ha : CircleActs C B cY a) (hb : CircleActs C B' cY b)
    (k : Multiplicative (H2 Y)) (x : SpinCClasses C B) :
    let H := MarkedIsoClass.changeMarking (κ := spinCProjection) j
    H (a.smul k x) = b.smul k (H x) := by
  let H := MarkedIsoClass.changeMarking (κ := spinCProjection) j
  have hn (x y : SpinCClasses C B) (e : a.smul k x = y) :
      b.smul k (H x) = H y := by
    induction x using Quot.ind with
    | _ A =>
      induction y using Quot.ind with
      | _ A' =>
        letI := A.topology
        letI := A'.topology
        exact TopologicalCriteria.circleMarking C j hcY a b ha hb k A.lift A'.lift e
  exact (hn x _ rfl).symm

end Comparison

/-- Pulling back two charts pulls back their transition function. -/
private theorem pullbackTransition {G X Y P : Type u} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    (B : PrincipalBundle G Y P) (f : C(X, Y)) (i j : PrincipalChart B.proj B.action)
    (x : X) (hi : f x ∈ i.baseSet) (hj : f x ∈ j.baseSet) :
    Specs.Geo0702.Core.Principal.PrincipalChart.transition
      (pullbackChart B f f.continuous i) (pullbackChart B f f.continuous j) ⟨x, hi, hj⟩ =
      Specs.Geo0702.Core.Principal.PrincipalChart.transition i j ⟨f x, hi, hj⟩ := by
  rfl

/-- A determinant presentation after pullback represents the pullback of
the original determinant line. Pullback charts may coincide, so the
comparison uses changes of charts over the actual common domains. -/
private theorem determinantClass_pull {n : ℕ} {X Y Q : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
    (B : PrincipalBundle (SpinCGroup.{u} n) Y Q) (f : C(X, Y))
    (L : HermitianLine Y (↥B.charts)) (hL : DeterminantPresentation B L)
    (N : HermitianLine X (↥(pullback B f f.continuous).charts))
    (hN : DeterminantPresentation (pullback B f f.continuous) N) :
    ofLine N = ofLine (pull L f f.continuous) := by
  classical
  let T := pull L f f.continuous
  have preimageChart (j : ↥(pullback B f f.continuous).charts) :
      ∃ i : ↥B.charts, pullbackChart B f f.continuous i.val = j.val := by
    obtain ⟨i, hi, e⟩ := j.property
    exact ⟨⟨i, hi⟩, e⟩
  choose old hold using preimageChart
  have hb (j : ↥(pullback B f f.continuous).charts) : N.baseSet j = T.baseSet (old j) := by
    rw [hN.1]
    change j.val.baseSet = f ⁻¹' L.baseSet (old j)
    rw [hL.1, ← hold j]
    rfl
  have hg (j j' : ↥(pullback B f f.continuous).charts) (x : X)
      (hj : x ∈ N.baseSet j) (hj' : x ∈ N.baseSet j') :
      N.g j j' x = T.g (old j) (old j') x := by
    have hbase (j : ↥(pullback B f f.continuous).charts) (hx : x ∈ N.baseSet j) :
        x ∈ j.val.baseSet := by simpa only [hN.1] using hx
    have hlbase (i : ↥B.charts) (hx : x ∈ T.baseSet i) : f x ∈ i.val.baseSet :=
      by simpa only [hL.1] using (show f x ∈ L.baseSet i from hx)
    rw [hN.2.1 _ _ _ (hbase _ hj) (hbase _ hj')]
    change _ = L.g (old j) (old j') (f x)
    rw [hL.2.1 _ _ _ (hlbase _ (hb j ▸ hj)) (hlbase _ (hb j' ▸ hj'))]
    have ht (a b : PrincipalChart (pullback B f f.continuous).proj
          (pullback B f f.continuous).action)
        (ea : a = pullbackChart B f f.continuous (old j).val)
        (eb : b = pullbackChart B f f.continuous (old j').val)
        (ha : x ∈ a.baseSet) (hb' : x ∈ b.baseSet) :
        Specs.Geo0702.Core.Principal.PrincipalChart.transition a b ⟨x, ha, hb'⟩ =
          Specs.Geo0702.Core.Principal.PrincipalChart.transition (old j).val (old j').val
            ⟨f x, hlbase _ (hb j ▸ hj), hlbase _ (hb j' ▸ hj')⟩ := by
      subst a
      subst b
      exact pullbackTransition B f _ _ x ha hb'
    exact congrArg (fun g => (determinantCharacter n g).down)
      (ht j.val j'.val (hold j).symm (hold j').symm (hbase _ hj) (hbase _ hj'))
  symm
  apply ofLine_unitary
  refine {
    scalar := fun j i x => T.g (old j) i x.val
    continuous_scalar := ?_
    compatible := ?_ }
  · intro j i
    exact continuousOn_iff_continuous_domRestrict.mp
      ((T.continuousOn_g (old j) i).mono (fun x hx => ⟨hb j ▸ hx.2, hx.1⟩))
  · intro i i' j j' x hi hi' hj hj'
    change T.g (old j) i x * T.g i i' x = N.g j j' x * T.g (old j') i' x
    rw [hg j j' x hj hj', T.comp (old j) i i' x (hb j ▸ hj) hi hi',
      T.comp (old j) (old j') i' x (hb j ▸ hj) (hb j' ▸ hj') hi']


private theorem pullbackDeterminantClass {n : ℕ} {X Y P Q I J : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [LinearOrder I] [LinearOrder J]
    {C : SpinCover n} {B : PrincipalBundle (FrameGroup.{u} n) Y P}
    (U : OpenCover (TopCat.of X) I) (V : OpenCover (TopCat.of Y) J)
    (hU : GoodCover U) (hUfin : LocallyFinite U.sets)
    (hV : GoodCover V) (hVfin : LocallyFinite V.sets)
    {cX : LineClasses X → H2 X} {cY : LineClasses Y → H2 Y}
    (hcX : IsClassification.{u,u} (X := TopCat.of X) cX)
    (hcY : IsClassification.{u,u} (X := TopCat.of Y) cY)
    (f : C(X, Y)) (A : SpinCLift C B Q) (d : H2 Y) (hd : HasDeterminantClass cY A d) :
    HasDeterminantClass cX (pullbackLift A f f.continuous)
      (Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2 d) := by
  obtain ⟨L, hL, rfl⟩ := hd
  let N := Spin.SpinCLift.determinantLine (pullback A.bundle f f.continuous)
  refine ⟨N.val, N.property, ?_⟩
  refine (congrArg cX (determinantClass_pull A.bundle f L hL N.val N.property)).trans ?_
  exact CircleBundles.naturality.{u,u,u}
    (X := TopCat.of X) (Y := TopCat.of Y)
    ⟨I, inferInstance, U, hU, hUfin⟩ ⟨J, inferInstance, V, hV, hVfin⟩
    hcX hcY (TopCat.ofHom f) L

private theorem determinantCriterion {n : ℕ} {Y P I : Type u}
    [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    [TopologicalSpace P] [LinearOrder I]
    (C : SpinCover n)
    (D : CentralDoubleCover (Geo0702.SpinStructureData.SpinCover.hom.{u} C))
    (B : PrincipalBundle (FrameGroup.{u} n) Y P)
    (U : OpenCover (TopCat.of Y) I) (hU : GoodCover U) (hfin : LocallyFinite U.sets)
    (w₂ : SingularClass Y) (hw : IsObstruction D B U w₂)
    (c : LineClasses Y → H2 Y) (hc : IsClassification.{u,u} (X := TopCat.of Y) c)
    (d : H2 Y) :
    (∃ (Q : Type u) (t : TopologicalSpace Q), letI := t
      ∃ A : SpinCLift C B Q, HasDeterminantClass c A d) ↔ rho₂ (TopCat.of Y) d = w₂ := by
  constructor
  · rintro ⟨Q, t, A, L, hL, rfl⟩
    letI := t
    exact TopologicalCriteria.determinantReduction C D B U hU w₂ hw c hc A L hL
  · exact TopologicalCriteria.determinantRealization C D B U hU hfin w₂ hw c hc d

/-- The CW comparison for marked Spin-c lifts and their determinants. -/
theorem spinCClassification : SpinCClassification.{u} := by
  classical
  intro m M _ S g
  dsimp only
  letI := (tangentRealization S).space.topology
  letI := S.topologicalManifold.hausdorff
  letI := S.topologicalManifold.secondCountable
  letI := SmoothManifolds.TopologicalManifold.regularSpace S.topologicalManifold
  letI : MetrizableSpace M := inferInstance
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  intro o B L J F C ι _ U
  let X := (nerve U.sets).Realization
  intro f h hf hh
  letI := F.topology
  let P := F.bundle.toPrincipalBundle
  let P' := pullback P h h.continuous
  let P'' := pullback P' f f.continuous
  let wM := w B.val 2 (by decide) C.rank
  let wX := Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 2 wM
  let f₂ := Cohomology.Spec.pullback ℤ (TopCat.ofHom f) 2
  let h₂ := Cohomology.Spec.pullback ℤ (TopCat.ofHom h) 2
  let κ := frameProjection C.rank (Specs.Geo0702.Spin.TopologicalCriteria.frameIdentification C)
  obtain ⟨D, i, _, _, _⟩ := TopologicalSpin.spinDoubleCover.{u} C
  obtain ⟨V, hmet, hpath, A, hstar, hV, _, _, hw, hobsX, huniqueX⟩ :=
    ModelObstruction.modelObstruction S g o B F C.rank C.identification C.standardFrame D U f h hf hh
  letI := hmet
  letI := hpath
  have hVfin : LocallyFinite V.sets := hstar.symm ▸ (Nerve.vertexStarCover U).2.1
  have hobsX' : IsObstruction D P' V wX := by
    change IsObstruction D P' V
      (Cohomology.Spec.pullback (ZMod 2) (TopCat.ofHom h) 2 (w B.val 2 (by decide) C.rank))
    rw [← hw]
    exact hobsX
  obtain ⟨I, ord, W, hW, hWfin⟩ := locallyFiniteGoodCover S g
  letI := ord
  obtain ⟨c, hc, _⟩ := TopologicalCriteria.criteria C D P W hW hWfin
  have hcM : c = wM :=
    SpinObstruction.spinObstruction S g o B F C.rank C.identification C.standardFrame D W hW c hc.1
  obtain ⟨e, he, _⟩ := TopologicalCriteria.criteria C D P' V hV hVfin
  have heX : e = wX := (huniqueX e he.1).trans hw
  have hobsM : IsObstruction D P W wM := hcM ▸ hc.1
  have existM := hcM ▸ hc.2.2.symm
  have existX := heX ▸ he.2.2.symm
  have hbeta := (Bockstein.naturality (TopCat.ofHom h)).2 wM
  have hinv₃ := integralPullbackLeftInverse f h hf 3
  have hbetaZero : beta (TopCat.of M) wM = 0 ↔ beta (TopCat.of X) wX = 0 := by
    rw [← hbeta, ← map_zero (Cohomology.Spec.pullback ℤ (TopCat.ofHom h) 3)]
    exact hinv₃.injective.eq_iff.symm
  have hfh := integralPullbackLeftInverse h f hh 2
  have hhf := integralPullbackLeftInverse f h hf 2
  obtain ⟨j₀, _, _⟩ := FrameTransport.frameAndTangentTransport g o F f h hf
  let j : PrincipalIso P'' P := isoTrans (flattenPullback P f h) j₀
  obtain ⟨cM, hcM'⟩ := CircleBundles.classification.{u,u} (TopCat.of M)
    ⟨I, ord, W, hW, hWfin⟩
  obtain ⟨cX, hcX'⟩ := CircleBundles.classification.{u,u} (TopCat.of X)
    ⟨ι, inferInstance, V, hV, hVfin⟩
  obtain ⟨a, ha, hau⟩ := TopologicalCriteria.circleTorsor C P W hW hWfin cM hcM'
  obtain ⟨b, hb, hbu⟩ := TopologicalCriteria.circleTorsor C P' V hV hVfin cX hcX'
  obtain ⟨a', ha', _⟩ := TopologicalCriteria.circleTorsor C P'' W hW hWfin cM hcM'
  let H := MarkedIsoClass.pullback (κ := κ) (P₀ := P) h h.continuous
  let F' := MarkedIsoClass.pullback (κ := κ) (P₀ := P') f f.continuous
  let G (j : PrincipalIso P'' P) := MarkedIsoClass.changeMarking (κ := κ) j ∘ F'
  have hH := pullbackEquivariant V W hV hVfin hW hWfin hcX' hcM' h a b ha hb
  have hG (j : PrincipalIso P'' P) (k : H2 X) (x : SpinCClasses C P') :
      G j (b.smul (Multiplicative.ofAdd k) x) =
        a.smul (Multiplicative.ofAdd (f₂ k)) (G j x) := by
    change MarkedIsoClass.changeMarking j (F' (b.smul (Multiplicative.ofAdd k) x)) = _
    have eq := pullbackEquivariant W V hW hWfin hV hVfin hcM' hcX' f b a' hb ha' k x
    exact (congrArg (MarkedIsoClass.changeMarking (κ := κ) j) eq).trans
      (markingEquivariant j hcM' a' a ha' ha _ (F' x))
  let eH (k : Multiplicative (H2 M)) : Multiplicative (H2 X) :=
    Multiplicative.ofAdd (h₂ (Multiplicative.toAdd k))
  let eG (k : Multiplicative (H2 X)) : Multiplicative (H2 M) :=
    Multiplicative.ofAdd (f₂ (Multiplicative.toAdd k))
  have eHG : Function.LeftInverse eG eH := fun k => congrArg Multiplicative.ofAdd (hhf k.toAdd)
  have eGH : Function.LeftInverse eH eG := fun k => congrArg Multiplicative.ofAdd (hfh k.toAdd)
  have hhBij : Function.Bijective H :=
    equivariant_bijective a b eH H (G j) ⟨eHG.injective, eGH.surjective⟩
      (map_zero h₂) hau hbu (fun k x => hH k.toAdd x)
  have hfBij (j : PrincipalIso P'' P) : Function.Bijective (G j) :=
    equivariant_bijective b a eG (G j) H ⟨eGH.injective, eHG.surjective⟩
      (map_zero f₂) hbu hau (fun k x => hG j k.toAdd x)
  refine ⟨hbeta, hbetaZero, existM, existX, hfh, hhf, ⟨j⟩,
    cM, cX, a, b, H, hcM', hcX', determinantCriterion C D P W hW hWfin wM hobsM cM hcM',
    determinantCriterion C D P' V hV hVfin wX hobsX' cX hcX',
    ha, hb, hau, hbu, hhBij, fun _ => rfl, hH, ?_, ?_⟩
  · exact pullbackDeterminantClass V W hV hVfin hW hWfin hcX' hcM' h
  · intro j
    refine ⟨G j, hfBij j, fun _ => rfl, hG j, ?_⟩
    intro Q t T d hd
    exact pullbackDeterminantClass W V hW hWfin hV hVfin hcM' hcX' f T d hd

end Geo0702.Spin.CWClassification
