import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerArcTube
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandTubes

noncomputable section
open scoped Manifold ContDiff Topology Function
open Set Filter JointTopology.HandleData
namespace IndexGeometry.TOP08.LayerArcTube
open Geometry BandArcSpec BandTubeSpec BandTubes
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Space} {q r : ℕ} {α : ℝ → M} {f g : Coord q r → M} {p : ℝ}

private lemma interiorTarget (h : M.model.boundary M = ∅) (x : M) :
    (extChartAt M.model x).target ∈ 𝓝 (extChartAt M.model x x) := by
  have hx := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).2
    (show x ∉ M.model.boundary M by simp [h])
  rw [← nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint hx)]
  exact extChartAt_target_mem_nhdsWithin x

private lemma regularOpen {U : Set (Coord q r)} (ho : IsOpen U)
    (hin : InjOn f U) (hr : ∀ z ∈ U, Regular M f z) :
    Topology.IsOpenEmbedding (U.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun z =>
      (hr z z.property).1.self_of_nhds.continuousAt.comp continuousAt_subtype_val)
    (fun x y e => Subtype.ext (hin x.property y.property e)) (IsOpenMap.of_nhds_le ?_)
  intro z
  change 𝓝 (f z.val) ≤ map (f ∘ Subtype.val) (𝓝 z)
  rw [← map_map,ho.isOpenEmbedding_subtypeVal.map_nhds_eq]
  let C := extChartAt M.model (f z.val)
  obtain ⟨hs,hb⟩ := chartRank (hr z z.property)
  have eq := (hs.self_of_nhds.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hb.bijective.2)
  have back : C.symm ∘ C ∘ f =ᶠ[𝓝 z.val] f := by
    filter_upwards [(hr z z.property).1.self_of_nhds.continuousAt
      (extChartAt_source_mem_nhds (I := M.model) (f z.val))] with y hy using C.left_inv hy
  calc
    _ = map C.symm (𝓝[range M.model] (C (f z.val))) :=
      (map_extChartAt_symm_nhdsWithin_range (I := M.model) (f z.val)).symm
    _ ≤ map C.symm (𝓝 ((C ∘ f) z.val)) := map_mono nhdsWithin_le_nhds
    _ = _ := by rw [← eq,map_map,map_congr back]

private lemma ends {a : unitInterval → M} {s : unitInterval} (h : EndChart a f s) :
    ∀ᶠ t in 𝓝 s.val, t ∈ Icc (0:ℝ) 1 → Good M (a ∘ clip) f t := by
  have reg : Regular M f (atTime q r s.val) := ⟨h.1,h.2.1⟩
  have hc : Continuous clip := continuous_projIcc
  have ht := hc.tendsto s.val
  rw [clip_val] at ht
  filter_upwards [ht.eventually h.2.2,timeCont.continuousAt.eventually (regular_near reg)]
    with t he hr
  intro hi
  rw [show clip t = ⟨t,hi⟩ from projIcc_of_mem _ _] at he
  exact ⟨he.trans (congrArg a (clip_val ⟨t,hi⟩).symm),hr⟩

local instance : ChartedSpace Half unitInterval := chartsI

private lemma arcCoordinates (c : BandArcSpec.Interval) (a : unitInterval → M)
    (ha : GEO12.Embedding (segment c) M a) (hp : p ∈ Ioo (0:ℝ) 1) :
    (∀ᶠ t in 𝓝 p, ContDiffAt ℝ ∞ (Ch M (a ∘ clip) p ∘ (a ∘ clip)) t) ∧
      Function.Injective (fderiv ℝ (Ch M (a ∘ clip) p ∘ (a ∘ clip)) p) := by
  let I := (segment c).model
  let : IsManifold I ∞ unitInterval := c.regular
  have hc : Continuous clip := continuous_projIcc
  have localClip (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      ContMDiffAt 𝓘(ℝ,ℝ) I ∞ clip s ∧ Function.Injective (mfderiv 𝓘(ℝ,ℝ) I clip s) := by
    obtain ⟨l,hl,il,el⟩ := intervalAffine c (clip s)
    have eq : writtenInExtChartAt 𝓘(ℝ,ℝ) I s clip =ᶠ[𝓝 s] l := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      change extChartAt I (clip s) (clip t) = l t
      rw [el,show clip t = ⟨t,ht.1.le,ht.2.le⟩ from projIcc_of_mem _ _]
    have sm : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ clip s := contMDiffAt_iff.mpr
      ⟨hc.continuousAt,(hl.contDiffAt.congr_of_eventuallyEq eq).contDiffWithinAt⟩
    refine ⟨sm,?_⟩
    rw [mfderiv,ite_eq_left (sm.mdifferentiableAt (by simp)),
      fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)]
    change Function.Injective (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ,ℝ) I s clip) s)
    rw [eq.fderiv_eq]
    exact il s
  let b := a ∘ clip
  have sm (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ b s :=
    (ha.1.1 _).comp s (localClip s hs).1
  constructor
  · filter_upwards [Ioo_mem_nhds hp.1 hp.2,(sm p hp).continuousAt
      (extChartAt_source_mem_nhds (I := M.model) (b p))] with s hs ht
    rw [extChartAt_source] at ht
    exact ((contMDiffAt_extChartAt' (I := M.model) ht).comp s (sm s hs)).contDiffAt
  have inj : Function.Injective (mfderiv 𝓘(ℝ,ℝ) M.model b p) := by
    unfold b
    rw [mfderiv_comp p ((ha.1.1 _).mdifferentiableAt (by simp))
      ((localClip p hp).1.mdifferentiableAt (by simp))]
    exact (ha.1.2 _).comp (localClip p hp).2
  rw [mfderiv,ite_eq_left ((sm p hp).mdifferentiableAt (by simp)),
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at inj
  exact inj

/-- Use a fixed linear complement of the tangent at the center of the chart. -/
private lemma middle (bd : M.model.boundary M = ∅) (dim : M.dim = q+(r+1))
    (c : BandArcSpec.Interval) (a : unitInterval → M)
    (ha : GEO12.Embedding (segment c) M a) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ u : Coord q r → M, ∀ᶠ s in 𝓝 p, Good M (a ∘ clip) u s := by
  let b := a ∘ clip
  let C := Ch M b p
  let F := C ∘ b
  obtain ⟨hs,hi⟩ := arcCoordinates c a ha hp
  obtain ⟨A,hA⟩ := completeLine dim (fderiv ℝ F p) hi
  let B := A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (V q × V r))
  let W : Coord q r → Fin M.dim → ℝ := fun z => F z.1 + B z.2
  have axis (s : ℝ) : W (atTime q r s) = C (b s) := by simp [W,atTime,F]
  have diff : HasFDerivAt W A.toContinuousLinearMap (atTime q r p) := by
    have D : HasFDerivAt F (fderiv ℝ F p) p :=
      (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    let x := atTime q r p
    let l := ContinuousLinearMap.fst ℝ ℝ (V q × V r)
    let m := ContinuousLinearMap.snd ℝ ℝ (V q × V r)
    convert (D.comp (f := l) x l.hasFDerivAt).add
      (B.hasFDerivAt.comp (f := m) x m.hasFDerivAt) using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro z
    change A z = fderiv ℝ F p z.1 + A (0,z.2)
    rw [← hA,← map_add]
    simp
  have reg : Regular M (C.symm ∘ W) (atTime q r p) := by
    apply fromChart (b p) (f := W)
    · rw [axis]; exact interiorTarget bd _
    · filter_upwards [continuousAt_fst.eventually hs] with y hy
      exact (hy.comp y contDiffAt_fst).add (B.contDiff.contDiffAt.comp y contDiffAt_snd)
    · exact ⟨A,diff.fderiv.symm⟩
  have cont : Continuous b := ha.2.continuous.comp continuous_projIcc
  refine ⟨C.symm ∘ W,?_⟩
  filter_upwards [cont.continuousAt (extChartAt_source_mem_nhds (I := M.model) (b p)),
    timeCont.continuousAt.eventually (regular_near reg)] with s hsrc hr
  exact ⟨by rw [Function.comp_apply,axis,C.left_inv hsrc],hr⟩

/-- Splice in an overlap where the first jets already match. Outside the
transition interval the formula never needs to evaluate an inverse chart. -/
private lemma splice {b : ℝ} (hp : p ∈ Ioo 0 b) (bd : M.model.boundary M = ∅)
    (h : ∀ᶠ t in 𝓝 p, Good M α f t ∧ Good M α g t)
    (eq : fderiv ℝ (Ch M α p ∘ f) (atTime q r p) =
          fderiv ℝ (Ch M α p ∘ g) (atTime q r p)) :
    ∃ w : Coord q r → M, w =ᶠ[𝓝 (atTime q r 0)] f ∧ w =ᶠ[𝓝 (atTime q r b)] g ∧
      ∀ t, (t < p → Good M α f t) → (p < t → Good M α g t) → Good M α w t := by
  let C := Ch M α p
  let x := atTime q r p
  obtain ⟨hf,hg⟩ := h.self_of_nhds
  obtain ⟨df,bi⟩ := hf.chart
  have dg := hg.chart.1
  have source : ∀ᶠ z in 𝓝 x, f z ∈ C.source ∧ g z ∈ C.source := by
    have src : C.source ∈ 𝓝 (α p) := extChartAt_source_mem_nhds (I := M.model) _
    apply Eventually.and
    · exact hf.2.1.self_of_nhds.continuousAt (by rw [hf.1]; exact src)
    · exact hg.2.1.self_of_nhds.continuousAt (by rw [hg.1]; exact src)
  have target : ∀ᶠ z in 𝓝 x, C.target ∈ 𝓝 ((C ∘ f) z) := by
    refine df.self_of_nhds.continuousAt.eventually (p := fun y => C.target ∈ 𝓝 y) ?_
    apply eventually_mem_nhds_iff.mpr
    change C.target ∈ 𝓝 (C (f (atTime q r p)))
    rw [hf.1]
    exact interiorTarget bd _
  have rank := regularBlend df.self_of_nhds dg.self_of_nhds eq bi
  have ct : ContinuousAt (atTime q r) p := timeCont.continuousAt
  have near := (isOpen_Ioo.eventually_mem hp).and (h.and (ct.eventually
    ((source.and (df.and dg)).eventually_nhds.and (target.and rank))))
  obtain ⟨l,d,⟨hl,hd⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨u,lu,up⟩ := exists_between hl
  obtain ⟨v,pv,vd⟩ := exists_between hd
  have uv := up.trans pv
  let χ := cutoff q r u v
  let J := (C ∘ f) + χ • ((C ∘ g) - (C ∘ f))
  let w := fun z : Coord q r => if z.1 < u then f z else if v < z.1 then g z else C.symm (J z)
  have left {t : ℝ} (ht : t < u) : w =ᶠ[𝓝 (atTime q r t)] f := by
    filter_upwards [continuousAt_fst (gt_mem_nhds ht)] with z hz using ite_eq_left hz
  have right {t : ℝ} (ht : v < t) : w =ᶠ[𝓝 (atTime q r t)] g := by
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with z hz
    exact (ite_eq_right (uv.trans hz).not_gt).trans (ite_eq_left hz)
  refine ⟨w,left (sub (show u ∈ Ioo l d from ⟨lu,up.trans hd⟩)).1.1,
    right (sub (show v ∈ Ioo l d from ⟨hl.trans pv,vd⟩)).1.2,?_⟩
  intro t ht kt
  by_cases a : t < u
  · exact (ht (a.trans up)).congr (left a)
  by_cases b' : v < t
  · exact (kt (pv.trans b')).congr (right b')
  obtain ⟨_,⟨ft,gt⟩,loc,tgt,rk⟩ := sub (show t ∈ Ioo l d from
    ⟨lu.trans_le (le_of_not_gt a),(le_of_not_gt b').trans_lt vd⟩)
  have smooth : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const _)
  have same := congrArg C (ft.1.trans gt.1.symm)
  have val : J (atTime q r t) = C (f (atTime q r t)) := by
    simp [J,Function.comp_apply,← same]
  have ok : Good M α (C.symm ∘ J) t := by
    refine ⟨by rw [Function.comp_apply,val,C.left_inv loc.self_of_nhds.1.1,ft.1],
      fromChart (α p) (f := J) (by rw [val]; exact tgt) ?_
        (rk same χ smooth.contDiffAt ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩)⟩
    filter_upwards [loc] with z hz
    exact hz.2.1.add (smooth.contDiffAt.smul (hz.2.2.sub hz.2.1))
  apply ok.congr
  filter_upwards [loc] with z hz
  change w z = C.symm (C (f z) + χ z • (C (g z) - C (f z)))
  unfold w
  split_ifs with a' b''
  · have zero : χ z = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a'.le) (sub_nonneg.mpr uv.le))
    rw [zero,zero_smul,add_zero,C.left_inv hz.1.1]
  · have one : χ z = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr uv)).mpr (by rw [one_mul]; exact sub_le_sub_right b''.le _))
    rw [one,one_smul,add_comm,sub_add_cancel,C.left_inv hz.1.2]
  · rfl

private def Reaches (α : ℝ → M) (f : Coord q r → M) (b : ℝ) : Prop :=
  ∃ w : Coord q r → M, w =ᶠ[𝓝 (atTime q r 0)] f ∧ ∀ t ∈ Icc 0 b, Good M α w t

private lemma advance (bd : M.model.boundary M = ∅) (hq : 1 ≤ q) (hr : 1 ≤ r)
    {l d b : ℝ} (hl : l < d) (hd : 0 < d) (db : d ≤ b)
    (reach : Reaches α f d) (hg : ∀ t ∈ Ioc l b, Good M α g t) :
    ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), w =ᶠ[𝓝 (atTime q r 0)] f ∧
      (∀ t ∈ Icc 0 b, Good M α w t) ∧ w =ᶠ[𝓝 (atTime q r b)] g ∘ changeAngle q L := by
  obtain ⟨u,eu,hu⟩ := reach
  obtain ⟨s,hs,sd⟩ := exists_between (max_lt hl hd)
  obtain ⟨ls,zs⟩ := max_lt_iff.mp hs
  have both : ∀ᶠ t in 𝓝 s, Good M α u t ∧ Good M α g t := by
    filter_upwards [Ioo_mem_nhds hs sd] with t ht
    obtain ⟨lt,zt⟩ := max_lt_iff.mp ht.1
    exact ⟨hu t ⟨zt.le,ht.2.le⟩,hg t ⟨lt,ht.2.le.trans db⟩⟩
  obtain ⟨a,za,as'⟩ := exists_between zs
  obtain ⟨du,ru⟩ := both.self_of_nhds.1.chart
  obtain ⟨dg,rg⟩ := both.self_of_nhds.2.chart
  obtain ⟨L,P,sm,fixP,invP,idP,matchP⟩ := matchAt hq hr du.self_of_nhds dg.self_of_nhds
    ru rg (both.mono fun _ h => congrArg (Ch M α s) (h.1.1.trans h.2.1.symm)) as'
  have ready : ∀ᶠ t in 𝓝 s, Good M α (u ∘ P) t ∧ Good M α (g ∘ changeAngle q L) t :=
    both.mono fun t h => ⟨h.1.pre sm (fixP t) (invP t),h.2.angle L⟩
  obtain ⟨w,left,right,hw⟩ := splice (b := b) ⟨zs,sd.trans_le db⟩ bd ready matchP
  refine ⟨w,L,left.trans (EventuallyEq.trans ?_ eu),?_,right⟩
  · filter_upwards [continuousAt_fst (gt_mem_nhds za)] with z hz using congrArg u (idP z hz.le)
  · intro t ht
    exact hw t (fun ts => (hu t ⟨ht.1,(ts.trans sd).le⟩).pre sm (fixP t) (invP t))
      (fun st => (hg t ⟨ls.trans st,ht.2⟩).angle L)

/-- Reachable right endpoints have supremum one. At the supremum we can
start the last splice strictly before it, inside any prescribed left collar. -/
private lemma along (bd : M.model.boundary M = ∅) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Icc (0:ℝ) 1 → Good M α f t)
    (hg : ∀ᶠ t in 𝓝 (1:ℝ), t ∈ Icc (0:ℝ) 1 → Good M α g t)
    (mid : ∀ t ∈ Ioo (0:ℝ) 1, ∃ u : Coord q r → M, ∀ᶠ s in 𝓝 t, Good M α u s) :
    ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), w =ᶠ[𝓝 (atTime q r 0)] f ∧
      (∀ t ∈ Icc 0 1, Good M α w t) ∧ w =ᶠ[𝓝 (atTime q r 1)] g ∘ changeAngle q L := by
  let S := {d ∈ Ioc (0:ℝ) 1 | Reaches α f d}
  have non : S.Nonempty := by
    obtain ⟨l,u,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
    obtain ⟨d,hd,du⟩ := exists_between (lt_min up zero_lt_one)
    obtain ⟨hdu,hd1⟩ := lt_min_iff.mp du
    refine ⟨d,⟨hd,hd1.le⟩,f,EventuallyEq.rfl,?_⟩
    intro t ht
    exact sub (show t ∈ Ioo l u from ⟨lo.trans_le ht.1,ht.2.trans_lt hdu⟩)
      ⟨ht.1,ht.2.trans hd1.le⟩
  have bound : 1 ∈ upperBounds S := fun _ h => h.1.2
  have sb : BddAbove S := ⟨1,bound⟩
  have finish {l b : ℝ} (hl : l < sSup S) (hb : sSup S ≤ b)
      {v : Coord q r → M} (hv : ∀ t ∈ Ioc l b, Good M α v t) :
      ∃ (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r), w =ᶠ[𝓝 (atTime q r 0)] f ∧
        (∀ t ∈ Icc 0 b, Good M α w t) ∧ w =ᶠ[𝓝 (atTime q r b)] v ∘ changeAngle q L := by
    obtain ⟨d,hd,ld⟩ := exists_lt_of_lt_csSup non hl
    exact advance bd hq hr ld hd.1.1 ((le_csSup sb hd).trans hb) hd.2 hv
  have le := csSup_le non bound
  have pos := non.choose_spec.1.1.trans_le (le_csSup sb non.choose_spec)
  rcases le.eq_or_lt with e|lt
  · obtain ⟨l,u,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg
    refine finish (max_lt (lo.trans_eq e.symm) pos) e.le ?_
    intro t ht
    obtain ⟨lt,zt⟩ := max_lt_iff.mp ht.1
    exact sub (show t ∈ Ioo l u from ⟨lt,ht.2.trans_lt up⟩) ⟨zt.le,ht.2⟩
  · obtain ⟨v,hv⟩ := mid _ ⟨pos,lt⟩
    obtain ⟨l,u,⟨lo,up⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
    obtain ⟨b,hb,hbu⟩ := exists_between (lt_min up lt)
    obtain ⟨bu,b1⟩ := lt_min_iff.mp hbu
    obtain ⟨w,_,hw,good,_⟩ := finish lo hb.le (v := v)
      (fun t ht => sub (show t ∈ Ioo l u from ⟨ht.1,ht.2.trans_lt bu⟩))
    exact (hb.not_ge (le_csSup sb (show b ∈ S from ⟨⟨pos.trans hb,b1.le⟩,w,hw,good⟩))).elim

theorem tube : tubeType := by
  intro M q r bd dim hq hr _ c a ha f g hf hg
  obtain ⟨w,L,left,axis,right⟩ := along bd (by omega : 1 ≤ q) (by omega : 1 ≤ r)
    (ends hf) (ends hg) (middle bd dim c a ha)
  have center (t : unitInterval) : w (line q r t) = a t :=
    (axis t.val t.property).1.trans (congrArg a (clip_val t))
  have reg (t : unitInterval) : Regular M w (line q r t) := (axis t.val t.property).2
  have inj : InjOn w (range (line q r)) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ eq
    exact congrArg (line q r) (ha.2.injective ((center s).symm.trans (eq.trans (center t))))
  obtain ⟨U,op,sub,univInj⟩ := inj.exists_isOpen_superset compactLine
    (by rintro _ ⟨t,rfl⟩; exact (reg t).1.self_of_nhds.continuousAt)
    (by rintro _ ⟨t,rfl⟩; exact (nearRegular (reg t)).1)
  have valid := smallBox (P := fun z => z ∈ U ∧ Regular M w z) (fun t =>
    (op.eventually_mem (sub (mem_range_self t))).and (regular_near (reg t)))
  have positive : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,good⟩ := (positive.and valid).exists
  refine ⟨δ,w,L,hδ,center,left,right,fun z hz =>
    (good z hz).2.1.self_of_nhds.contMDiffWithinAt,fun z hz => (good z hz).2.2,?_⟩
  exact regularOpen (isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball))
    (univInj.mono fun z hz => (good z hz).1) (fun z hz => (good z hz).2)

end IndexGeometry.TOP08.LayerArcTube
