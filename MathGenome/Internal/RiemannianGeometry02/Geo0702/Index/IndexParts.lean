import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexParts
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.SegmentExtension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicCriticalityCorners
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Index.IndexParts

open Set Filter MeasureTheory
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData P202.LeviCivitaData
  P202.MetricData P202.GeodesicData
open SmoothManifolds.FrameData
open P202.Geometry
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Index.IndexData Specs.Geo0702.Index.IndexParts

open private base_smooth fieldRegular_c1 fieldRegular_mono partition_union
  from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.IndexData

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {C : Connection (tangentBundle S)} {a b : ℝ}

noncomputable abbrev isJacobiOnPiece := @IsJacobiOnPiece
noncomputable abbrev jacobiBoundarySum :=
  @Specs.Geo0702.Index.IndexParts.jacobiBoundarySum

private theorem piece_order (P : Partition a b) (i : Fin (P.interiorNodes + 1)) :
    P.node i.castSucc < P.node i.succ :=
  P.strictMono (Fin.castSucc_lt_succ (i := i))

private theorem piece_smooth (γ : Segment C a b) (P : Partition a b)
    (i : Fin (P.interiorNodes + 1)) :
    P202.FirstVariationData.SmoothVariationOn S (fun z => baseCurve γ z.2) 1
      (P.node i.castSucc) (P.node i.succ) := by
  have hleft : a ≤ P.node i.castSucc :=
    (P.piece_subset i (left_mem_Icc.mpr (piece_order P i).le)).1
  have hright : P.node i.succ ≤ b :=
    (P.piece_subset i (right_mem_Icc.mpr (piece_order P i).le)).2
  exact SecondVariation.smoothVariationOn_mono_interval (base_smooth γ) hleft hright

theorem indexIntegrable : IndexIntegrable.{u} := by
  intro n M _ S C a b γ g R V W
  obtain ⟨P, hP⟩ := V.property
  obtain ⟨Q, hQ⟩ := W.property
  obtain ⟨T, hT⟩ := partition_union P Q
  have hV i := fieldRegular_c1 le_rfl
    (fieldRegular_mono (hP (hT i).1.choose) (hT i).1.choose_spec)
  have hW i := fieldRegular_c1 le_rfl
    (fieldRegular_mono (hQ (hT i).2.choose) (hT i).2.choose_spec)
  have hsmooth : P202.FirstVariationData.SmoothVariationOn S (fun z => baseCurve γ z.2) 1
      (T.node 0) (T.node (Fin.last (T.interiorNodes + 1))) := by
    simpa only [T.first, T.last] using base_smooth γ
  simpa only [T.first, T.last] using
    SecondVariation.indexIntegrand_piecewise_intervalIntegrable g C R T.node
      T.strictMono hsmooth hV hW

theorem indexSymmetric : IndexSymmetric.{u} := by
  intro n M _ S C a b γ g hC R hR m hm
  have h (V W : γ.Field) : indexIntegral g R γ V W = indexIntegral g R γ W V :=
    SecondVariation.indexForm_symmetric g C hC R hR (baseCurve γ) a b
      (extendField γ V) (extendField γ W)
  exact ⟨fun V W => h V.val W.val, fun V W => h V.val.val W.val.val⟩

theorem indexSubdivision : IndexSubdivision.{u} := by
  intro n M _ S C a b γ g R P V W hV hW
  have hcV i := fieldRegular_c1 le_rfl (hV i)
  have hcW i := fieldRegular_c1 le_rfl (hW i)
  have hsmooth : P202.FirstVariationData.SmoothVariationOn S (fun z => baseCurve γ z.2) 1
      (P.node 0) (P.node (Fin.last (P.interiorNodes + 1))) := by
    simpa only [P.first, P.last] using base_smooth γ
  have h := SecondVariation.indexForm_subdivision_of_integrable g C R P.node
    P.strictMono hsmooth hcV hcW (fun i =>
      SecondVariation.indexIntegrand_intervalIntegrable g C R (piece_order P i)
        (piece_smooth γ P i) (hcV i) (hcW i))
  simpa only [P.first, P.last, indexIntegral] using h

theorem indexRestriction : IndexRestriction.{u} := by
  intro n M _ S C a b γ g R V W l r hal hlr hrb
  classical
  obtain ⟨P, hP⟩ := V.property
  obtain ⟨Q, hQ⟩ := W.property
  obtain ⟨T, hT⟩ := partition_union P Q
  unfold P202.SecondVariationData.indexForm
  refine PiecewiseCurves.integral_eq_of_eqOn_off_finite
    (insert r (Finset.univ.image T.node)) ?_
  intro t ht hnot
  rw [uIoc_of_le hlr.le] at ht
  have hne : ∀ i, t ≠ T.node i := by
    intro i hi
    exact hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩))
  have htr : t < r :=
    lt_of_le_of_ne ht.2 (fun h => hnot (h ▸ Finset.mem_insert_self _ _))
  obtain ⟨i, hi⟩ := PiecewiseCurves.exists_piece_between_nodes T.node
    (T.first.symm ▸ hal.trans_lt ht.1) (T.last.symm ▸ htr.trans_le hrb) hne
  let x := max l (T.node i.castSucc)
  let y := min r (T.node i.succ)
  have hxy : t ∈ Ioo x y := ⟨max_lt ht.1 hi.1, lt_min htr hi.2⟩
  have hsmall : Icc x y ⊆ T.piece i :=
    Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hT i
  have hV := fieldRegular_c1 le_rfl (fieldRegular_mono (hP j) (hsmall.trans hj))
  have hW := fieldRegular_c1 le_rfl (fieldRegular_mono (hQ k) (hsmall.trans hk))
  have hγ := base_smooth γ
  have hlt := hxy.1.trans hxy.2
  have hlx : l ≤ x := le_max_left _ _
  have hyr : y ≤ r := min_le_left _ _
  have hbig := SecondVariation.indexIntegrand_restrict g C R hγ
    (hal.trans hlx) (hyr.trans hrb) hlt hV hW hxy
  have hmid := SecondVariation.indexIntegrand_restrict g C R
    (SecondVariation.smoothVariationOn_mono_interval hγ hal hrb) hlx hyr hlt hV hW hxy
  exact hbig.trans hmid.symm

theorem indexSplit : IndexSplit.{u} := by
  intro n M _ S C a b γ g R V W c hac hcb
  have hint := indexIntegrable g R V W
  have hleft : uIcc a c ⊆ uIcc a b := by
    simp only [uIcc_of_le hac.le, uIcc_of_le γ.ordered.le]
    exact Icc_subset_Icc le_rfl hcb.le
  have hright : uIcc c b ⊆ uIcc a b := by
    simp only [uIcc_of_le hcb.le, uIcc_of_le γ.ordered.le]
    exact Icc_subset_Icc hac.le le_rfl
  rw [← indexRestriction g R V W le_rfl hac hcb.le,
    ← indexRestriction g R V W hac.le hcb le_rfl]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hleft) (hint.mono_set hright)).symm

private theorem piece_velocity (γ : Segment C a b) {l r t : ℝ}
    (hsub : Icc l r ⊆ Icc a b) (hlr : l < r)
    (hγ : P202.FirstVariationData.SmoothVariationOn S (fun z => baseCurve γ z.2) 1 l r)
    (ht : t ∈ Icc l r) :
    P202.SecondVariationData.segmentTangent S (baseCurve γ) l r t =
      (γ.phaseRepresentative t).2 := by
  obtain ⟨I, q, hI, hq, heq⟩ := γ.extends_geodesic
  have hphase : EqOn q γ.phaseRepresentative (Icc l r) := by
    intro s hs
    change q s = γ.phase (projIcc a b γ.ordered.le s)
    rw [projIcc_of_mem γ.ordered.le (hsub hs)]
    exact heq ⟨s, hsub hs⟩
  have hb : EqOn (fun s => (q s).1) (baseCurve γ) (Icc l r) :=
    fun _ hs => congrArg Sigma.fst (hphase hs)
  have hv := (hq t (hI (hsub ht))).1
  obtain ⟨hc, e, he, hp, hd⟩ := hv
  have hv' : HasVelocityWithinAt S (fun s => (q s).1) (Icc l r) t (q t).2 :=
    ⟨hc.mono (subset_univ _), e, he, hp, hd.mono (subset_univ _)⟩
  have hv'' := GeodesicCriticalityCorners.hasVelocityWithinAt_congr_eqOn ht hb hv'
  have hcast : cast (congrArg (TangentSpace S) (hb ht)) (q t).2 =
      (γ.phaseRepresentative t).2 :=
    eq_of_heq ((cast_heq _ _).trans (Sigma.ext_iff.mp (hphase ht)).2)
  rw [hcast] at hv''
  exact CurveCovariantDerivative.velocity_unique ht (uniqueDiffOn_Icc hlr t ht)
    (FirstVariation.segmentVelocity_spec hγ (by norm_num) ht) hv''

private theorem green_on_piece (γ : Segment C a b) (g : RiemannianMetric S)
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (P : Partition a b)
    (i : Fin (P.interiorNodes + 1)) (J W : γ.Field)
    (hJ : FieldRegularOn 1 γ J (P.piece i)) (hW : FieldRegularOn 1 γ W (P.piece i))
    (hJac : IsJacobiOnPiece γ R J (P.piece i)) :
    let l := P.node i.castSucc
    let r := P.node i.succ
    let trace := fun t => pairing g (baseCurve γ t)
      (covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (P.piece i) t)
      (extendField γ W t)
    P202.SecondVariationData.indexForm g C R (baseCurve γ) l r
      (extendField γ J) (extendField γ W) = trace r - trace l := by
  dsimp only
  let l := P.node i.castSucc
  let r := P.node i.succ
  have hlr : l < r := piece_order P i
  obtain ⟨D, hD⟩ := hJac
  have hγ := piece_smooth γ P i
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hc := FirstVariation.variation_coordinateC1On_slice hγ hzero
  have hcc := FirstVariation.variation_continuousOn_slice hγ hzero
  have hJ' := fieldRegular_c1 le_rfl hJ
  have hW' := fieldRegular_c1 le_rfl hW
  let F := fun t => pairing g (baseCurve γ t) (D t) (extendField γ W t)
  have hDJ (t : ℝ) (ht : t ∈ Icc l r) :
      covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (Icc l r) t = D t :=
    CurveCovariantDerivative.covariantDerivativeWithin_eq C ht
      (uniqueDiffOn_Icc hlr t ht) (hD t ht).1
  have hF (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt F (P202.SecondVariationData.indexIntegrand g C R (baseCurve γ)
        l r (extendField γ J) (extendField γ W) t) (Icc l r) t := by
    have hDW := (CurveCovariantDerivative.segment_derivative C hlr hc hcc hW' ht).1
    have hd := ParallelTransport.metric_pairing_deriv C g hC.2 ht
      (uniqueDiffOn_Icc hlr t ht) (hD t ht).2 hDW
    change HasDerivWithinAt F
      (pairing g (baseCurve γ t)
        (-(R.val (baseCurve γ t) (extendField γ J t)
          (γ.phaseRepresentative t).2 (γ.phaseRepresentative t).2)) (extendField γ W t) +
        pairing g (baseCurve γ t) (D t)
          (covariantDerivativeWithin C (baseCurve γ) (extendField γ W) (Icc l r) t))
      (Icc l r) t at hd
    rw [LinearMap.BilinForm.neg_left (R₁ := ℝ) (M₁ := TangentSpace S (baseCurve γ t))
      (B₁ := pairing g (baseCurve γ t))] at hd
    unfold P202.SecondVariationData.indexIntegrand
    rw [hDJ t ht, piece_velocity γ (P.piece_subset i) hlr hγ ht]
    simpa only [neg_add_eq_sub] using hd
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le
    (fun t ht => (hF t ht).continuousWithinAt)
    (fun t ht => (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (SecondVariation.indexIntegrand_intervalIntegrable g C R hlr hγ hJ' hW')
  change P202.SecondVariationData.indexForm g C R (baseCurve γ) l r
    (extendField γ J) (extendField γ W) =
      pairing g (baseCurve γ r)
        (covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (Icc l r) r)
        (extendField γ W r) -
      pairing g (baseCurve γ l)
        (covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (Icc l r) l)
        (extendField γ W l)
  rw [hDJ l (left_mem_Icc.mpr hlr.le), hDJ r (right_mem_Icc.mpr hlr.le)]
  exact hFTC

theorem jacobiGreenOnPartition : JacobiGreenOnPartition.{u} := by
  intro n M _ S C a b γ g hC R P J W hJ hW hJac
  rw [indexSubdivision g R P J W hJ hW]
  apply Finset.sum_congr rfl
  intro i _
  exact green_on_piece γ g hC R P i J W (hJ i) (hW i) (hJac i)

private theorem fieldRegular_one {γ : Segment C a b} {m : ℕ∞} (hm : 1 ≤ m)
    {U : γ.Field} {K : Set ℝ} (h : FieldRegularOn m γ U K) :
    FieldRegularOn 1 γ U K := by
  intro t ht O hO e hp
  obtain ⟨f, hf, heq⟩ := h t ht O hO e hp
  exact ⟨f, hf.of_le (WithTop.coe_le_coe.mpr hm), heq⟩

theorem piecewiseJacobiGreen : PiecewiseJacobiGreen.{u} := by
  intro n M _ S C a b γ g hC R P m hm J W hJac
  obtain ⟨A, hA⟩ := J.property
  obtain ⟨B, hB⟩ := W.property
  obtain ⟨T, hT⟩ := partition_union A B
  obtain ⟨Q, hQ⟩ := partition_union P T
  have hreg i : FieldRegularOn 1 γ J.val (Q.piece i) ∧
      FieldRegularOn 1 γ W.val (Q.piece i) := by
    obtain ⟨k, hk⟩ := (hQ i).2
    obtain ⟨⟨j, hj⟩, ⟨w, hw⟩⟩ := hT k
    exact ⟨fieldRegular_one hm (fieldRegular_mono (hA j) (hk.trans hj)),
      fieldRegular_one hm (fieldRegular_mono (hB w) (hk.trans hw))⟩
  refine ⟨Q, fun i => (hQ i).1, hreg,
    jacobiGreenOnPartition g hC R Q J.val W.val (fun i => (hreg i).1) (fun i => (hreg i).2) ?_⟩
  intro i
  obtain ⟨j, hj⟩ := (hQ i).1
  obtain ⟨D, hD⟩ := hJac j
  exact ⟨D, fun t ht => ⟨
    SecondVariation.hasCovariantDerivativeWithinAt_mono C (hD t (hj ht)).1 hj,
    SecondVariation.hasCovariantDerivativeWithinAt_mono C (hD t (hj ht)).2 hj⟩⟩

private theorem jacobi_c1On (γ : Segment C a b) (g : RiemannianMetric S)
    (hC : IsLeviCivita g C) (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (J D : γ.Field) (hJac : γ.IsJacobiJet R J D) :
    C1FieldOn (B := tangentBundle S) (baseCurve γ) (extendField γ J) (Icc a b) := by
  obtain ⟨I, q, hsub, hq, heq⟩ := γ.extends_geodesic
  have hab : a < b := γ.ordered
  let δ := restrictSegmentValue C I q hq hab hsub
  have hδ : γ = δ := by
    rcases γ with ⟨hab, phase, hex⟩
    have hphase : phase = fun t : Icc a b => q t.val :=
      funext fun t => (heq t).symm
    unfold δ restrictSegmentValue
    cases hphase
    rfl
  subst γ
  obtain ⟨Jo, Do, hJo, hmatch⟩ :=
    (Geo0702.jacobiJet_extends g C hC R hR I q hq δ.ordered hsub J D).mp hJac
  have hJc := IndexLemma.jacobi_c1FieldOn C R I q hq ⟨Do, hJo⟩
  have htime t (ht : t ∈ Icc a b) : (projIcc a b δ.ordered.le t).val = t :=
    congrArg Subtype.val (projIcc_of_mem δ.ordered.le ht)
  have hbase : EqOn (fun t => (q t).1) (baseCurve δ) (Icc a b) :=
    fun t ht => congrArg (fun s => (q s).1) (htime t ht).symm
  have hJfield t (ht : t ∈ Icc a b) : HEq (Jo t) (extendField δ J t) := by
    rw [extendField, ite_eq_left (show _ ∧ _ from ht)]
    change HEq (Jo t) (J (projIcc a b δ.ordered.le t))
    have h₁ : HEq (Jo t) (Jo (projIcc a b δ.ordered.le t).val) := by rw [htime t ht]
    exact h₁.trans (heq_of_eq (hmatch (projIcc a b δ.ordered.le t)).1)
  intro t ht
  obtain ⟨O, hO, e, hp, f, hf, hval, heqf⟩ := hJc t (hsub ht)
  have hcoeff := GeodesicCriticalityCorners.coefficientsAlong_congr_eqOn e hbase hJfield
  have hnear : coefficientsAlong e (fun s => (q s).1) Jo =ᶠ[𝓝[Icc a b] t]
      coefficientsAlong e (baseCurve δ) (extendField δ J) :=
    mem_of_superset self_mem_nhdsWithin (fun s hs => hcoeff hs)
  exact ⟨O, hO, e, hbase ht ▸ hp, f, hf, (hcoeff ht).symm.trans hval,
    hnear.symm.trans (heqf.filter_mono (nhdsWithin_mono _ hsub))⟩

theorem jacobiGreen : JacobiGreen.{u} := by
  intro n M _ S C a b γ g hC R hR m hm J D W hJac
  obtain ⟨P, hP⟩ := W.property
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hSmooth := base_smooth γ
  have hCoord := FirstVariation.variation_coordinateC1On_slice hSmooth hzero
  have hCont := FirstVariation.variation_continuousOn_slice hSmooth hzero
  have hJc := jacobi_c1On γ g hC R hR J D hJac
  have hRegular i : FieldRegularOn 1 γ J (P.piece i) := by
    apply fieldRegular_mono (K := Icc a b) _ (P.piece_subset i)
    intro t ht O hO e hp
    exact IndexLemma.c1_coefficients_in_frame hCoord hCont hJc e ht hp
  have hfirst i t (ht : t ∈ P.piece i) :
      HasCovariantDerivativeWithinAt C (baseCurve γ) (extendField γ J) (P.piece i) t
        (γ.fieldRepresentative D t) := by
    have hd := SecondVariation.hasCovariantDerivativeWithinAt_mono C
      (hJac t (P.piece_subset i ht)).1 (P.piece_subset i)
    exact SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht hd
      (fun s hs => by rw [extendField, ite_eq_left (show a ≤ s ∧ s ≤ b from P.piece_subset i hs)])
  have hJpiece i : IsJacobiOnPiece γ R J (P.piece i) := by
    refine ⟨γ.fieldRepresentative D, fun t ht => ⟨hfirst i t ht, ?_⟩⟩
    have hmem := P.piece_subset i ht
    rw [extendField, ite_eq_left (show a ≤ t ∧ t ≤ b from hmem)]
    exact SecondVariation.hasCovariantDerivativeWithinAt_mono C (hJac t hmem).2 (P.piece_subset i)
  have htrace i t (ht : t ∈ P.piece i) :
      covariantDerivativeWithin C (baseCurve γ) (extendField γ J) (P.piece i) t =
        γ.fieldRepresentative D t :=
    CurveCovariantDerivative.covariantDerivativeWithin_eq C ht
      (uniqueDiffOn_Icc (piece_order P i) t ht) (hfirst i t ht)
  rw [jacobiGreenOnPartition g hC R P J W.val hRegular
    (fun i => fieldRegular_one hm (hP i)) hJpiece]
  calc
    _ = ∑ i : Fin (P.interiorNodes + 1),
        ((fun t => pairing g (baseCurve γ t) (γ.fieldRepresentative D t) (extendField γ W.val t))
          (P.node i.succ) -
        (fun t => pairing g (baseCurve γ t) (γ.fieldRepresentative D t) (extendField γ W.val t))
          (P.node i.castSucc)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [htrace i _ (right_mem_Icc.mpr (piece_order P i).le),
        htrace i _ (left_mem_Icc.mpr (piece_order P i).le)]
    _ = _ := by
      rw [FirstVariation.sum_segment_boundary P.node (fun _ t =>
        pairing g (baseCurve γ t) (γ.fieldRepresentative D t) (extendField γ W.val t))]
      simp only [sub_self, Finset.sum_const_zero, add_zero]
      let F := fun t => pairing g (baseCurve γ t) (γ.fieldRepresentative D t) (extendField γ W.val t)
      exact congrArg₂ (· - ·) (congrArg F P.last) (congrArg F P.first)

theorem jacobiGreenFixed : JacobiGreenFixed.{u} := by
  intro n M _ S C a b γ g hC R hR m hm J W D hJac
  change indexIntegral g R γ J.val.val W.val.val = 0
  rw [jacobiGreen g hC R hR hm J.val.val D W.val hJac]
  have ha : extendField γ W.val.val a = 0 := by
    have ht : a ∈ Icc a b := left_mem_Icc.mpr γ.ordered.le
    rw [extendField, ite_eq_left (show _ ∧ _ from ht)]
    change W.val.val (projIcc a b γ.ordered.le a) = 0
    rw [projIcc_of_mem γ.ordered.le ht]
    exact W.property.1
  have hb : extendField γ W.val.val b = 0 := by
    have ht : b ∈ Icc a b := right_mem_Icc.mpr γ.ordered.le
    rw [extendField, ite_eq_left (show _ ∧ _ from ht)]
    change W.val.val (projIcc a b γ.ordered.le b) = 0
    rw [projIcc_of_mem γ.ordered.le ht]
    exact W.property.2
  simp only [ha, hb, map_zero, sub_self]

end Geo0702.Index.IndexParts
