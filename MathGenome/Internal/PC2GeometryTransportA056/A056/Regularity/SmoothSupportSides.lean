import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_DE_GIORGI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConstantDistribution
import Mathlib.MeasureTheory.Function.Jacobian
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff ENNReal
namespace A056.Sides
open PerimeterScaling PerimeterLimit
open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity
variable {n m : ℕ} {Ω s W : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}
  {x e : E n} {g : E n → ℝ}

lemma axis (P : G n m) (hd : n = m + 1) :
    ∃ e : E n, ‖e‖ = 1 ∧ P.val e = 0 ∧ ∀ z, perpProj P z = ⟪e,z⟫ • e := by
  have h := (planeSubspace P).finrank_add_finrank_orthogonal
  rw [show Module.finrank ℝ (planeSubspace P) = m from P.property.2,
    finrank_euclideanSpace_fin] at h
  have h1 : Module.finrank ℝ (planeSubspace P)ᗮ = 1 := by omega
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (planeSubspace P)ᗮ ≠ ⊥ by intro he; rw [he,finrank_bot] at h1; contradiction)
  let a := ‖u‖⁻¹ • u
  have ha : ‖a‖ = 1 := norm_smul_inv_norm hn
  have hm : a ∈ (planeSubspace P)ᗮ := Submodule.smul_mem _ _ hu
  have he : (ℝ ∙ a) = (planeSubspace P)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hm))
      (by rw [h1,finrank_span_singleton (norm_ne_zero_iff.mp (by rw [ha]; norm_num))])
  refine ⟨a,ha,?_,fun z => ?_⟩
  · exact (congrArg (fun T : E n →L[ℝ] E n => T a) (plane_projection P)).trans
      (((planeSubspace P).starProjection_apply_eq_zero_iff).mpr hm)
  · rw [plane_perp_projection]
    exact (congrArg (fun V : Submodule ℝ (E n) => V.starProjection z) he.symm).trans
      (Submodule.starProjection_unit_singleton ℝ ha z)

structure Patch (W : Set (E n)) (g : E n → ℝ) : Prop where
  op : IsOpen W
  smooth : ContDiffOn ℝ ∞ g W
  reg : ∀ y ∈ W, gradient g y ≠ 0
  neg : IsConnected {y ∈ W | g y < 0}
  pos : IsConnected {y ∈ W | 0 < g y}
  null : ∀ᵐ y ∂volume, y ∈ W → g y ≠ 0

lemma chart (a : Ω) (ha : IsSmoothSupportPoint m μ a) :
    ∃ W g, Patch W g ∧ a.val ∈ W ∧ W ⊆ Ω ∧
      ∀ y ∈ W, (y ∈ Subtype.val '' μ.support ↔ g y = 0) := by
  obtain ⟨hd,hs,P,f,r,hr,hu,hf,hgraph⟩ := ha
  obtain ⟨e,he,hp,hperp⟩ := axis P hd
  have en : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  let x := a.val
  let B := ball x r
  let L := fun z => x + P.val z
  let h := fun z => ⟪e,f (L z)⟫
  let F := fun z => x + (z + h z • e)
  let Q := fun y => (y - x) - h (y - x) • e
  let g := fun y => ⟪e,y - x⟫ - h (y - x)
  have shift (z : E n) (t : ℝ) : h (z + t • e) = h z := by simp [h,L,hp]
  have back (z) : Q (F z) = z := by simp [Q,F,shift]
  have front (y) : F (Q y) = y := by
    have eq : h (Q y) = h (y-x) := by simp [h,Q,L,hp]
    unfold F
    rw [eq]
    simp [Q]
  have line (y) (t : ℝ) : g (y + t • e) = g y + t := by
    simp only [g,add_sub_right_comm y _ x,shift,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,he]
    ring
  have graph (y) (hy : y ∈ B) : y ∈ Subtype.val '' μ.support ↔ g y = 0 := by
    rw [hgraph y hy,hperp,hperp,smul_left_injective ℝ en |>.eq_iff,← sub_eq_zero]
  have hx : x ∈ B := mem_ball_self hr
  have hz : h 0 = 0 := by
    simpa [g] using (graph x hx).mp ⟨a,hs,rfl⟩
  have hl : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have hh : ContDiffOn ℝ ∞ h (L ⁻¹' B) :=
    contDiffOn_const.inner ℝ (hf.comp hl.contDiffOn (mapsTo_preimage _ _))
  have hF : ContDiffOn ℝ ∞ F (L ⁻¹' B) :=
    contDiffOn_const.add (contDiffOn_id.add (hh.smul contDiffOn_const))
  have ho : IsOpen (L ⁻¹' B) := isOpen_ball.preimage hl.continuous
  have h0 : (0 : E n) ∈ L ⁻¹' B := by simpa [L] using hx
  have hF0 : F 0 = x := by simp [F,hz]
  obtain ⟨d,hd',hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds h0)
    ((hF.continuousOn.continuousAt (ho.mem_nhds h0)) (isOpen_ball.mem_nhds
      (show F 0 ∈ B by rwa [hF0]))))
  let D := ball (0 : E n) d
  let W := F '' D
  have hw : W ⊆ B := by rintro _ ⟨z,hz,rfl⟩; exact (hb hz).2
  have hlw : MapsTo (fun y => y-x) W (L ⁻¹' B) := by
    rintro _ ⟨z,hz,rfl⟩
    simpa [F,L,hp] using (show L z ∈ B from (hb hz).1)
  have ow : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hc : ContinuousAt h (y-x) := hh.continuousOn.continuousAt (ho.mem_nhds (hlw hy))
    have cq : ContinuousAt Q y := continuousAt_id.sub continuousAt_const |>.sub
      ((hc.comp (f := fun t => t - x) (continuousAt_id.sub continuousAt_const)).smul continuousAt_const)
    have hq : Q y ∈ D := by obtain ⟨z,hz,rfl⟩ := hy; rwa [back]
    filter_upwards [cq (isOpen_ball.mem_nhds hq)] with b hbb using ⟨Q b,hbb,front b⟩
  have hg : ContDiffOn ℝ ∞ g W :=
    (contDiffOn_const.inner ℝ (contDiffOn_id.sub contDiffOn_const)).sub
      (hh.comp (contDiffOn_id.sub contDiffOn_const) hlw)
  have val (z) : g (F z) = ⟪e,z⟫ := by
    simp [g,F,shift,inner_add_right,real_inner_smul_right,he]
  have split (p : ℝ → Prop) : {y ∈ W | p (g y)} = F '' (D ∩ {z | p ⟪e,z⟫}) := by
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,⟨hz,by simpa [val] using hy⟩,rfl⟩
    · rintro ⟨z,⟨hz,hy⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by rwa [val]⟩
  have cf : ContDiffOn ℝ ∞ F D := hF.mono fun _ hz => (hb hz).1
  have lin : IsLinearMap ℝ (fun z => ⟪e,z⟫) := (innerSL ℝ e).isLinear
  refine ⟨W,g,⟨ow,hg,?_,?_,?_,?_⟩,⟨0,mem_ball_self hd',hF0⟩,hw.trans hu,
    fun y hy => graph y (hw hy)⟩
  · intro y hy hn
    have ht := (((hg.differentiableOn (by simp) y hy).differentiableAt
      (ow.mem_nhds hy)).hasGradientAt.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero_right
    have ht' := tendsto_nhds_unique ht (b := (1 : ℝ)) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [line,inv_mul_cancel₀ (show 0 < t from ht).ne'])
    simp [hn] at ht'
  · rw [split (· < 0)]
    apply IsConnected.image _ _ (cf.continuousOn.mono inter_subset_left)
    refine ⟨⟨(-d/2) • e,?_,?_⟩,((convex_ball _ _).inter (convex_halfSpace_lt lin 0)).isPreconnected⟩
    · simp [D,mem_ball,norm_smul,he,abs_of_pos hd',show d/2 < d by linarith]
    · simp [real_inner_smul_right,he] <;> linarith
  · rw [split (0 < ·)]
    apply IsConnected.image _ _ (cf.continuousOn.mono inter_subset_left)
    refine ⟨⟨(d/2) • e,?_,?_⟩,((convex_ball _ _).inter (convex_halfSpace_gt lin 0)).isPreconnected⟩
    · simp [D,mem_ball,norm_smul,he,abs_of_pos hd',show d/2 < d by linarith]
    · simp [real_inner_smul_right,he,hd']
  · rw [ae_iff]
    simp only [not_forall,ne_eq,not_not,exists_prop]
    rw [split (· = 0)]
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((cf.differentiableOn (by simp)).mono inter_subset_left)
    apply measure_mono_null inter_subset_right
    simpa only [ae_iff,ne_eq,not_not,real_inner_comm e] using Rigidity.off_plane he 0


lemma restrictPolar (ho : IsOpen Ω) (hs : NullMeasurableSet s volume)
    (hp : IsOutwardPolar s μ ν) :
    HasLocallyFinitePerimeter Ω (s ∩ Ω) ∧ IsOutwardPolar (s ∩ Ω) μ ν := by
  have hn := hs.inter ho.measurableSet.nullMeasurableSet
  have h : IsOutwardPolar (s ∩ Ω) μ ν := by
    apply (outward_iff ho hn (radon ho hp) hp.1 hp.2.1).mpr
    intro X hX
    rw [← (outward_iff ho hs (radon ho hp) hp.1 hp.2.1).mp hp X hX,
      ← BV.action_eq _ hX.2.2,← BV.action_eq _ hX.2.2]
    apply setIntegral_congr_fun ho.measurableSet
    intro y hy
    by_cases h : y ∈ s <;> simp [characteristic,hy,h]
  exact ⟨(consequences ho inter_subset_right hn h).1,h⟩

open Smoothing in
lemma constSide (ho : IsOpen Ω) (hs : NullMeasurableSet s volume)
    (hp : IsOutwardPolar s μ ν) (ow : IsOpen W) (cw : IsConnected W)
    (hw : W ⊆ Ω) (off : ∀ y ∈ W, y ∉ Subtype.val '' μ.support) :
    ∃ b : Prop, ∀ᵐ y ∂volume, y ∈ W → (y ∈ s ↔ b) := by
  have hi : LocallyIntegrableOn (characteristic s) W := by
    rw [locallyIntegrableOn_iff ow.isLocallyClosed]
    exact fun K _ hk => charLoc (Ω := univ) hs K hk (subset_univ _)
  obtain ⟨c,hc⟩ := constantFunction W _ ow cw.2 hi (by
    intro v φ hφ hk ht
    obtain ⟨hX,div⟩ := testField v hφ hk
    have sub := (tsupport_smul_subset_left φ (fun _ => v)).trans ht
    have eq := (outward_iff ho hs (radon ho hp) hp.1 hp.2.1).mp hp _
      ⟨hX.1,hX.2.1,sub.trans hw⟩
    rw [← BV.action_eq _ sub] at eq
    have hz : (∫ y in W, characteristic s y * fderiv ℝ φ y v) = 0 := by
      simp_rw [div] at eq
      refine eq.trans ?_
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.support_mem_ae] with y hy
      have hn : y.val ∉ tsupport φ := fun h => off _ (ht h) ⟨y,hy,rfl⟩
      simp [image_eq_zero_of_notMem_tsupport hn]
    simp only [Pi.zero_apply,byFunction,List.length_cons,List.length_nil,diff,smul_eq_mul,
      zero_add,pow_one,one_mul,neg_mul,mul_neg,mul_comm _ (characteristic s _),integral_neg,hz,neg_zero])
  refine ⟨c = 1,?_⟩
  filter_upwards [(ae_restrict_iff' ow.measurableSet).mp hc] with y hy hyw
  rw [← hy hyw]
  by_cases h : y ∈ s <;> simp [characteristic,h]


lemma flip (p : Patch W g) : Patch W (-g) := by
  refine ⟨p.op,p.smooth.neg,?_,by simpa using p.pos,by simpa using p.neg,by simpa using p.null⟩
  intro y hy
  have h : gradient (-g) y = -gradient g y := by
    unfold gradient
    rw [fderiv_neg,map_neg]
  rw [h]
  exact neg_ne_zero.mpr (p.reg y hy)

def Occupies (s W : Set (E n)) (g : E n → ℝ) :=
  ∀ᵐ y ∂volume, y ∈ W → (y ∈ s ↔ g y < 0) ∧ (y ∉ s ↔ 0 < g y)

lemma orient (ho : IsOpen Ω) (hs : NullMeasurableSet s volume)
    (hp : IsOutwardPolar s μ ν) (a : Ω) (ha : IsSmoothSupportPoint m μ a) :
    ∃ W g, Patch W g ∧ a.val ∈ W ∧ W ⊆ Ω ∧
      (∀ y ∈ W, (y ∈ Subtype.val '' μ.support ↔ g y = 0)) ∧ Occupies s W g := by
  obtain ⟨W,g,p,haW,hw,hg⟩ := chart a ha
  obtain ⟨b,hb⟩ := constSide ho hs hp
    (p.smooth.continuousOn.isOpen_inter_preimage p.op (isOpen_Iio (a := 0))) p.neg
    (inter_subset_left.trans hw) (fun y hy h => hy.2.ne ((hg y hy.1).mp h))
  obtain ⟨c,hc⟩ := constSide ho hs hp
    (p.smooth.continuousOn.isOpen_inter_preimage p.op (isOpen_Ioi (a := 0))) p.pos
    (inter_subset_left.trans hw) (fun y hy h => hy.2.ne' ((hg y hy.1).mp h))
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp p.op _ haW
  obtain ⟨ht,hq⟩ := restrictPolar ho hs hp
  obtain ⟨h1,h2⟩ := (reducedBorel ho ht hq).2.2.2.2.2 a ha.2.1 r hr (hsub.trans hw)
  have diff : ¬ (b ↔ c) := by
    intro eq
    have h : ∀ᵐ y ∂volume, y ∈ ball a.val r → (y ∈ s ∩ Ω ↔ b) := by
      filter_upwards [hb,hc,p.null] with y H K N hy
      have yw := hsub hy
      rw [mem_inter_iff,and_iff_left (hw yw)]
      rcases (N yw).lt_or_gt with l|l
      · exact H ⟨yw,l⟩
      · exact (K ⟨yw,l⟩).trans eq.symm
    by_cases h' : b
    · apply h2.ne'
      suffices ∀ᵐ y ∂volume, y ∉ ball a.val r \ (s ∩ Ω) by
        simpa only [ae_iff,not_not,setOf_mem_eq] using this
      filter_upwards [h] with y hy k using k.2 ((hy k.1).mpr h')
    · apply h1.ne'
      suffices ∀ᵐ y ∂volume, y ∉ (s ∩ Ω) ∩ ball a.val r by
        simpa only [ae_iff,not_not,setOf_mem_eq] using this
      filter_upwards [h] with y hy k using h' ((hy k.2).mp k.1)
  by_cases h : b
  · refine ⟨W,g,p,haW,hw,hg,?_⟩
    filter_upwards [hb,hc,p.null] with y H K N hy
    rcases (N hy).lt_or_gt with l|l
    · simp [l,not_lt.mpr l.le,(H ⟨hy,l⟩).mpr h]
    · have hn : y ∉ s := fun t => diff (iff_of_true h ((K ⟨hy,l⟩).mp t))
      simp [l,not_lt.mpr l.le,hn]
  · refine ⟨W,-g,flip p,haW,hw,fun y hy => by simp [hg y hy],?_⟩
    filter_upwards [hb,hc,p.null] with y H K N hy
    rcases (N hy).lt_or_gt with l|l
    · have hn : y ∉ s := fun t => h ((H ⟨hy,l⟩).mp t)
      simp [l,not_lt.mpr l.le,hn]
    · have hc' : c := by by_contra t; exact diff (iff_of_false h t)
      simp [l,not_lt.mpr l.le,(K ⟨hy,l⟩).mpr hc']


def field (g : E n → ℝ) (x : E n) := ‖gradient g x‖⁻¹ • gradient g x

lemma fieldSmooth (p : Patch W g) : ContDiffOn ℝ ∞ (field g) W := by
  have h : ContDiffOn ℝ ∞ (gradient g) W :=
    (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp_contDiffOn
      (p.smooth.fderiv_of_isOpen p.op (by simp))
  exact ((h.norm ℝ p.reg).inv fun y hy => norm_ne_zero_iff.mpr (p.reg y hy)).smul h

lemma expandAE (a : Occupies s W g) (x : E n) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂volume, x + r • z ∈ W → 0 < g (x + r • z) → z ∉ η x r '' (s ∩ Ω) := by
  let T := {y | ¬ (y ∈ W → (y ∈ s ↔ g y < 0) ∧ (y ∉ s ↔ 0 < g y))}
  have ht : volume T = 0 := ae_iff.mp a
  have hn : ∀ᵐ z ∂volume, z ∉ η x r '' T := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq]
    rw [volumeScaling x hr T,ht,mul_zero]
  filter_upwards [hn] with z hz hw hg hmem
  obtain ⟨y,hy,rfl⟩ := hmem
  have k : x + r • η x r y = y := by simp [η,smul_inv_smul₀ hr.ne']
  rw [k] at hw hg
  exact hz ⟨y,fun H => ((H hw).2.mpr hg) hy.1,rfl⟩

lemma identifyNormal [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω (s ∩ Ω))
    (hp : IsOutwardPolar (s ∩ Ω) μ ν) (p : Patch W g) (a : Occupies s W g)
    (hx : x ∈ W) (hz : g x = 0) (hr : x ∈ reducedBoundary μ ν) :
    reducedNormal μ ν x = field g x := by
  let v := reducedNormal μ ν x
  let u := field g x
  have hv : ‖v‖ = 1 := by
    obtain ⟨w,hw,hw'⟩ := hr.2
    simp [v,reducedNormal,hr,hw.limUnder_eq,hw']
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (p.reg x hx)
  by_contra hn
  have hlt := (inner_lt_one_iff_real_of_norm_eq_one hv hu).mpr hn
  have hneg : ⟪u-v,v⟫ < 0 := by
    rw [inner_sub_left,real_inner_comm v u,real_inner_self_eq_norm_sq,hv]
    linarith
  have hpos : 0 < ⟪gradient g x,u-v⟫ := by
    have he : 0 < ⟪u,u-v⟫ := by
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hu,real_inner_comm v u]
      linarith
    change 0 < ⟪‖gradient g x‖⁻¹ • gradient g x,u-v⟫ at he
    rw [real_inner_smul_left] at he
    exact pos_of_mul_pos_right he (by positivity)
  let S := {z | ⟪z,v⟫ < 0}
  have op : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds hneg)
    ((isOpen_lt continuous_const (show Continuous (fun z => ⟪gradient g x,z⟫) by
      fun_prop)).mem_nhds hpos))
  let K := closedBall (u-v) (d/2)
  have hk := isCompact_closedBall (u-v) (d/2)
  have : NeZero (volume.restrict K) := ⟨by
    rw [Ne,Measure.restrict_eq_zero]
    exact (measure_closedBall_pos volume _ (half_pos hd)).ne'⟩
  let f := fun r => characteristic (η x r '' (s ∩ Ω))
  have hl : Tendsto (fun r => eLpNorm (f r - characteristic S) 1 (volume.restrict K))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht := (perimeterBlowup ho hs hp x hr).1 K hk
    refine (show Tendsto (fun r => ENNReal.ofReal
      (∫ z in K, ‖f r z - characteristic S z‖)) (𝓝[>] 0) (𝓝 0) by
        simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hi : Integrable (f r - characteristic S) (volume.restrict K) :=
      (charLoc (Ω := univ) (imageNull x hr' hs.2.1) K hk (subset_univ _)).sub
        (charLoc (Ω := univ) op.measurableSet.nullMeasurableSet K hk (subset_univ _))
    rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_enorm hi
  obtain ⟨r,ht,hlim⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hl).exists_seq_tendsto_ae'
  have hall : ∀ᵐ z ∂volume, ∀ i, 0 < r i → x + r i • z ∈ W →
      0 < g (x + r i • z) → z ∉ η x (r i) '' (s ∩ Ω) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => expandAE a x hi
  obtain ⟨z,hzlim,hzK,hallz⟩ := (hlim.and ((ae_restrict_mem measurableSet_closedBall).and
    (ae_restrict_of_ae hall))).exists
  obtain ⟨hzs,hzpos⟩ := hD (closedBall_subset_ball (half_lt_self hd) hzK)
  have der := ((p.smooth.differentiableOn (by simp) x hx).differentiableAt
    (p.op.mem_nhds hx)).hasGradientAt.hasFDerivAt.hasLineDerivAt z
  have hslope := (der.tendsto_slope_zero_right.comp ht).eventually (lt_mem_nhds hzpos)
  have ty : Tendsto (fun i => x + r i • z) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((ht.mono_right nhdsWithin_le_nhds).smul_const z)
  have zero : Tendsto (fun i => f (r i) z) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hslope,ht.eventually self_mem_nhdsWithin,ty.eventually
      (p.op.mem_nhds hx)] with i hi hi' hiw
    change 0 < (r i)⁻¹ * (g (x + r i • z) - g x) at hi
    rw [hz,sub_zero] at hi
    have hh := hallz i hi' hiw (pos_of_mul_pos_right hi (inv_nonneg.mpr (show 0 < r i from hi').le))
    simp [f,characteristic,hh]
  have eq := tendsto_nhds_unique zero hzlim
  simp [characteristic,hzs] at eq


set_option maxHeartbeats 600000 in
lemma averageLimit (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν)
    (p : Patch W g) (h : ∀ᵐ y ∂μ, y.val ∈ W → ν y = field g y.val)
    (a : Ω) (ha : a ∈ μ.support) (hw : a.val ∈ W) :
    Tendsto (polarAverage μ ν a.val) (𝓝[>] 0) (𝓝 (field g a.val)) := by
  have := (radon ho hp).2.1
  obtain ⟨d,hd,hd'⟩ := (μ.finiteAt_nhds a).exists_mem_basis (Metric.nhds_basis_ball)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc := (fieldSmooth p).continuousOn.continuousAt (p.op.mem_nhds hw)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (inter_mem (p.op.mem_nhds hw)
    (hc (ball_mem_nhds _ (half_pos hε))))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd hb)] with r hr
  let B := ball a r
  let v := field g a.val
  have hfin : μ B < ⊤ := (measure_mono (ball_subset_ball
    (le_trans hr.2.le (min_le_left _ _)))).trans_lt hd'
  have hpos := (Measure.mem_support_iff_forall a).mp ha B (ball_mem_nhds _ hr.1)
  have hm : 0 < μ.real B := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hbound : ∀ᵐ y ∂μ.restrict B, ‖ν y - v‖ ≤ ε/2 := by
    filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_ball] with y hy hyB
    have hy' : y.val ∈ ball a.val b :=
      ball_subset_ball (le_trans hr.2.le (min_le_right _ _)) hyB
    obtain ⟨hyW,hval⟩ := hb' hy'
    rw [hy hyW,← dist_eq_norm]
    exact le_of_lt (show dist (field g y.val) v < ε/2 from hval)
  have : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hi : IntegrableOn ν B μ :=
    Integrable.of_bound hp.1.restrict.aestronglyMeasurable 1
      (ae_restrict_of_ae (hp.2.1.mono fun _ hy => hy.le))
  change dist ((μ.real B)⁻¹ • ∫ y in B, ν y ∂μ) v < ε
  rw [dist_eq_norm,← setAverage_eq]
  nth_rw 1 [← setAverage_const hpos.ne' hfin.ne v]
  rw [← setAverage_sub hi (integrableOn_const hfin.ne),setAverage_eq,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const_ae (f := ν - fun _ => v) hfin hbound) (inv_nonneg.mpr hm.le)) ?_
  rw [inv_mul_lt_iff₀ hm,mul_comm]
  exact mul_lt_mul_of_pos_left (half_lt_self hε) hm

end A056.Sides

namespace A056
open Sides

theorem smoothSupportSides : smoothSupportSidesSpec := by
  intro n m Ω s μ ν ho hs hp a ha
  have hd := ha.1
  have : NeZero n := ⟨by omega⟩
  have := (PerimeterLimit.radon ho hp).2.1
  obtain ⟨W,g,p,haW,hw,hg,occ⟩ := orient ho hs hp a ha
  obtain ⟨ht,hq⟩ := restrictPolar ho hs hp
  have hν : ∀ᵐ y ∂μ, y.val ∈ W → ν y = field g y.val := by
    filter_upwards [Surface.carried ho hp] with y hy hyW
    exact hy.2.trans (identifyNormal ho ht hq p occ hyW ((hg _ hyW).mp ⟨y,hy.1.1.choose_spec,rfl⟩) hy.1)
  have allPts (y) (hy : y ∈ W) (hz : g y = 0) :
      y ∈ reducedBoundary μ ν ∧ reducedNormal μ ν y = field g y := by
    obtain ⟨z,hz',rfl⟩ := (hg _ hy).mpr hz
    have hl := averageLimit ho hp p hν z hz' hy
    have hr : z.val ∈ reducedBoundary μ ν :=
      ⟨⟨z.property,hz'⟩,field g z.val,hl,norm_smul_inv_norm (p.reg _ hy)⟩
    exact ⟨hr,by rw [reducedNormal,ite_eq_left hr,hl.limUnder_eq]⟩
  refine ⟨W,g,field g,p.op,haW,hw,p.smooth,p.neg,p.pos,
    (ae_restrict_iff' p.op.measurableSet).mpr occ,fieldSmooth p,
    fun y hy => ⟨p.reg y hy,rfl,hg y hy,allPts y hy⟩,hν,?_⟩
  have eq : W ∩ reducedBoundary μ ν = {y ∈ W | g y = 0} := by
    ext y
    exact ⟨fun h => ⟨h.1,(hg y h.1).mp ⟨⟨y,h.2.1.choose⟩,h.2.1.choose_spec,rfl⟩⟩,
      fun h => ⟨h.1,(allPts y h.1 h.2).1⟩⟩
  rw [(deGiorgi ho ht hq).2.2.1,Measure.restrict_restrict p.op.measurableSet,eq,
    show n - 1 = m by omega]

end A056

