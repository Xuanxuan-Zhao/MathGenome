import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ReducedBorel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace CompactlySupported
namespace A056
namespace Reduced
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}

lemma divInt {X : E n → E n} (h : IsBVTest Ω X) :
    ∫ x, divergence X x ∂euclideanVolume n = 0 := by
  have hi : Integrable (fderiv ℝ X) (euclideanVolume n) :=
    (h.1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (h.2.1.fderiv ℝ)
  have he : (∫ x, fderiv ℝ X x ∂euclideanVolume n) = 0 := by
    ext1 v
    rw [ContinuousLinearMap.integral_apply hi]
    have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := euclideanVolume n) (f := fun _ => (1 : ℝ)) (g := X) (v := v)
      (by simp) (by simpa using (ContinuousLinearMap.apply ℝ (E n) v).integrable_comp hi)
      (by simpa using (h.1.continuous.integrable_of_hasCompactSupport h.2.1 : Integrable X (euclideanVolume n)))
      (fun _ _ => differentiableAt_const _) (fun _ _ => h.1.differentiable one_ne_zero _)
    simpa using H
  let T : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ (E n) A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ (E n)) A.toLinearMap B.toLinearMap
      map_smul' := fun c A => map_smul (LinearMap.trace ℝ (E n)) c A.toLinearMap }
  change (∫ x, T.toContinuousLinearMap (fderiv ℝ X x) ∂euclideanVolume n) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hi, he,map_zero]

lemma complement (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) :
    HasLocallyFinitePerimeter Ω (Ω \ s) ∧ IsOutwardPolar (Ω \ s) μ (-ν) := by
  obtain ⟨ha,hb,D,hD,rfl,hp⟩ := hp
  have hm := ho.measurableSet.nullMeasurableSet (μ := euclideanVolume n) |>.diff hs.2.1
  have hl : L1Loc Ω (characteristic (Ω \ s)) := by
    intro K hK _
    haveI : IsFiniteMeasure ((euclideanVolume n).restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact (integrable_const (1 : ℝ)).indicator₀ (hm.mono_ac Measure.restrict_le_self.absolutelyContinuous)
  let M : LocalVectorMeasure Ω (E n) := ⟨fun W => -D.val W, by
    constructor
    · intro W
      rw [VectorMeasure.variation_neg]
      exact D.property.1 W
    · intro U W h
      rw [VectorMeasure.restrict_neg,D.property.2 U W h]⟩
  have hg : RepresentsGradient Ω (characteristic (Ω \ s)) M := by
    refine ⟨hl,fun X h W hw => ?_⟩
    change (∫ᵛ x, X x.val ∂[innerSL ℝ; -D.val W]) = _
    rw [VectorMeasure.integral_neg_vectorMeasure,hD.2 X h W hw]
    unfold distributionalGradient
    rw [BV.action_eq _ h.2.2,BV.action_eq _ h.2.2]
    have e : (fun x => characteristic (Ω \ s) x * divergence X x) =
        fun x => divergence X x - characteristic s x * divergence X x := by
      funext x
      by_cases hx : x ∈ Ω
      · by_cases hxs : x ∈ s <;> simp [characteristic,hx,hxs]
      · simp [BV.divZero (mt (@h.2.2 x) hx)]
    have hi : Integrable (divergence X) (euclideanVolume n) :=
      by
        have h1 : L1Loc Ω (fun _ => 1) := fun K hK _ => integrableOn_const hK.measure_lt_top.ne
        simpa using BV.intTest h1 h
    unfold BV.action
    rw [e,integral_sub hi (BV.intTest hD.1 h),divInt h,zero_sub]
  refine ⟨⟨sdiff_subset,hm,(bvVariation_theorem ho hl).1.mpr ⟨M,hg⟩⟩,
    ha.neg,?_,M,hg,?_,?_⟩
  · simpa using hb
  · ext A hA
    rw [D.variation_apply A hA,M.variation_apply A hA]
    simp [M]
  · intro W A hA
    change (-D.val W) A = _
    rw [neg_apply,hp W A hA]
    simp [integral_neg]

lemma phase (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν) (x : Ω) (hx : x ∈ μ.support)
    (r : ℝ) (hr : 0 < r) (hsub : ball x.val r ⊆ Ω) :
    0 < euclideanVolume n (s ∩ ball x.val r) := by
  obtain ⟨_,_,D,hD,rfl,_⟩ := hp
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (continuous_subtype_val.continuousAt
    (ball_mem_nhds x.val hr))
  rw [← (bvVariation_theorem ho hD.1).2.1 D hD |>.2.2 _ isOpen_ball hsub] at hpos
  by_contra! h
  apply hpos.not_ge
  refine iSup_le fun X => iSup_le fun _ => iSup_le fun _ => ?_
  have he : (fun y => characteristic s y * divergence X y) =ᵐ[(euclideanVolume n).restrict
      (ball x.val r)] fun _ => (0 : ℝ) := by
    have hn : ∀ᵐ y ∂euclideanVolume n, y ∉ s ∩ ball x.val r :=
      ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using nonpos_iff_eq_zero.mp h)
    filter_upwards [ae_restrict_of_ae hn, ae_restrict_mem measurableSet_ball] with y hy hy'
    simp [characteristic,show y ∉ s from fun a => hy ⟨a,hy'⟩]
  simp [integral_congr_ae he]

lemma avgMeas [SFinite μ] (ha : AEMeasurable ν μ) (r : ℝ) :
    Measurable (fun x => polarAverage μ ν x r) := by
  let S := {p : E n × Ω | dist p.2.val p.1 < r}
  have hm : MeasurableSet S :=
    (isOpen_lt (continuous_snd.subtype_val.dist continuous_fst) continuous_const).measurableSet
  have hi := (((ha.measurable_mk.comp measurable_snd).indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable
  apply (measurable_measure_prodMk_left (ν := μ) hm).ennreal_toReal.inv.smul
  convert hi using 1
  funext x
  let B : Set Ω := Subtype.val ⁻¹' ball x r
  change (∫ y in B, ν y ∂μ) = ∫ y, B.indicator (ha.mk ν) y ∂μ
  rw [integral_indicator (measurable_subtype_coe measurableSet_ball)]
  exact integral_congr_ae (ae_restrict_of_ae ha.ae_eq_mk)

lemma ratCast : Tendsto (fun q : ℚ => (q : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  intro S hs
  obtain ⟨u,hu,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨b,hb,hbu⟩ := exists_rat_btwn (show (0 : ℝ) < u from hu)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b,Rat.cast_pos.mp hb, fun q hq =>
    h ⟨Rat.cast_pos.mpr hq.1,(Rat.cast_lt.mpr hq.2).trans hbu⟩⟩

lemma fromRat [IsLocallyFiniteMeasure μ] (ha : AEMeasurable ν μ) (hb : ∀ᵐ y ∂μ, ‖ν y‖ = 1)
    (x : Ω) (hx : x ∈ μ.support) (v : E n)
    (ht : Tendsto (fun q : ℚ => polarAverage μ ν x q) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨U,hxU,hU,hfinU⟩ := μ.exists_isOpen_measure_lt_top x
  obtain ⟨d,hd,hdU⟩ := Metric.isOpen_iff.mp hU x hxU
  have hfin := (measure_mono hdU).trans_lt hfinU
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b,hb0,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε))
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨min d (b : ℝ), lt_min hd (Rat.cast_pos.mpr hb0),?_⟩
  intro r hr
  obtain ⟨hrd,hrb⟩ := lt_min_iff.mp hr.2
  let B (u : ℝ) : Set Ω := Subtype.val ⁻¹' ball x.val u
  have hf : μ (B r) < ∞ := (measure_mono (ball_subset_ball hrd.le : B r ⊆ ball x d)).trans_lt hfin
  have hp := (Measure.mem_support_iff_forall x).mp hx (B r) (ball_mem_nhds x hr.1)
  let I := {q : ℚ // (q : ℝ) < r}
  obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr.1
  haveI : Nonempty I := ⟨⟨q,hqr⟩⟩
  let A (i : I) := B i.val
  have hm : Monotone A := fun _ _ h => preimage_mono (ball_subset_ball (Rat.cast_le.mpr h))
  have he : (⋃ i, A i) = B r := by
    refine Subset.antisymm (iUnion_subset fun i => preimage_mono (ball_subset_ball i.property.le)) ?_
    intro y hy
    obtain ⟨t,ht',ht''⟩ := exists_rat_btwn (show dist y.val x.val < r from hy)
    exact mem_iUnion.mpr ⟨⟨t,ht''⟩,ht'⟩
  haveI : IsFiniteMeasure (μ.restrict (B r)) := isFiniteMeasure_restrict.mpr hf.ne
  have hi : IntegrableOn ν (⋃ i, A i) μ := by
    rw [he]
    exact (integrable_const (1 : ℝ)).mono' ha.restrict.aestronglyMeasurable
      (ae_restrict_of_ae (hb.mono fun _ h => h.le))
  have ht1 := tendsto_setIntegral_of_monotone
    (fun i => measurable_subtype_coe measurableSet_ball) hm hi
  have ht2 := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he] at ht1 ht2
  have H : Tendsto (fun i : I => polarAverage μ ν x i.val) atTop (𝓝 (polarAverage μ ν x r)) :=
    (((ENNReal.tendsto_toReal hf.ne).comp ht2).inv₀ (ENNReal.toReal_pos hp.ne' hf.ne).ne').smul ht1
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (H.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop (⟨q,hqr⟩ : I)] with i hi'
  exact le_of_lt (hb' (show i.val ∈ Ioo 0 b from
    ⟨lt_of_lt_of_le (Rat.cast_pos.mp hq) hi',Rat.cast_lt.mp (i.property.trans hrb)⟩))

lemma borelResult (ho : IsOpen Ω) [IsLocallyFiniteMeasure μ] (ha : AEMeasurable ν μ)
    (hb : ∀ᵐ y ∂μ, ‖ν y‖ = 1) :
    MeasurableSet (reducedBoundary μ ν) ∧ Measurable (reducedNormal μ ν) := by
  haveI := ho.locallyCompactSpace
  let F := fun (q : ℚ) (x : E n) => polarAverage μ ν x q
  have hf : ∀ q, Measurable (F q) := fun q => avgMeas ha q
  have hS : MeasurableSet (Subtype.val '' μ.support : Set (E n)) :=
    (MeasurableEmbedding.subtype_coe ho.measurableSet).measurableSet_image'
      Measure.isClosed_support.measurableSet
  have hB : MeasurableSet (reducedBoundary μ ν) := by
    convert hS.inter ((measurableSet_exists_tendsto (l := 𝓝[>] 0) hf).inter
      (measurableSet_tendsto_fun (l := 𝓝[>] 0) (fun q => (hf q).norm)
        (measurable_const (a := (1 : ℝ))))) using 1
    ext x
    constructor
    · rintro ⟨⟨hx,hs⟩,v,ht,hv⟩
      exact ⟨⟨⟨x,hx⟩,hs,rfl⟩,⟨v,ht.comp ratCast⟩,hv ▸ (ht.comp ratCast).norm⟩
    · rintro ⟨⟨y,hy,rfl⟩,⟨v,ht⟩,hn⟩
      exact ⟨⟨y.property,hy⟩,v,fromRat ha hb y hy v ht,tendsto_nhds_unique ht.norm hn⟩
  refine ⟨hB, measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℚ))
    (fun q => (hf q).indicator hB) (tendsto_pi_nhds.mpr fun x => ?_)⟩
  by_cases hx : x ∈ reducedBoundary μ ν
  · obtain ⟨v,ht,_⟩ := hx.2
    simpa [hx,reducedNormal,ht.limUnder_eq,F,Function.comp_def] using ht.comp ratCast
  · simp [hx,reducedNormal,tendsto_const_nhds]

open RadonRepresentation

/-- Identify each finite restriction by the unique dual-valued representation. -/
lemma dualGradient (ho : IsOpen Ω) {u : E n → ℝ} (hu : L1Loc Ω u)
    (D : LocalVectorMeasure Ω (E n)) (hg : RepresentsGradient Ω u D) :
    ∃ m, Represents (BV.L ho hu) m ∧ ∀ W : RCOpen Ω, ∀ A : Set Ω, MeasurableSet A →
      m.val W A = -InnerProductSpace.toDual ℝ (E n) (D.val W A) := by
  haveI := ho.locallyCompactSpace
  letI := borel (Dual (E n))
  haveI : BorelSpace (Dual (E n)) := ⟨rfl⟩
  obtain ⟨σ,ha,hb,hp⟩ := ((bvVariation_theorem ho hu).2.1 D hg).2.1
  let e := InnerProductSpace.toDual ℝ (E n)
  have ht : Measurable (fun x => -e (σ x)) := (e.continuous.measurable.comp ha).neg
  have ht1 : ∀ᵐ x ∂D.variation, ‖-e (σ x)‖ = 1 := hb.mono fun x h => by simp [h]
  obtain ⟨m,hm,hd⟩ := BV.unitDensity ho D.variation_radon ht ht1
  refine ⟨m,⟨m.variation_radon,_,ht,hm.symm ▸ ht1,?_,?_⟩,?_⟩
  · rw [hm]
    exact hd
  · intro f
    obtain ⟨U,hU,hs,hc⟩ :=
      exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
    let W : RCOpen Ω := ⟨U,hU,hc⟩
    have h := BV.extTest ho f
    have he : (fun x : Ω => BV.extend f x) = ⇑f.val := funext (BV.extVal f)
    have eq := hg.2 _ h W (by rw [← BV.suppEq ho,he]; exact hs)
    rw [he,BV.polarPair ha hb hp f.val W hs,distributionalGradient,BV.action_eq _ h.2.2] at eq
    change BV.action u (BV.extend f) = _
    rw [hm,← neg_eq_iff_eq_neg.mpr eq,← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg Neg.neg (real_inner_comm (σ x) (f.val x)))
  · intro W A hA
    haveI : IsFiniteMeasure (D.variation.restrict W.val) := by
      rw [D.variation_restrict]
      exact D.property.1 W
    rw [hd,hp,withDensityᵥ_apply (BV.unitInt ht (ae_restrict_of_ae ht1)) hA,
      withDensityᵥ_apply (BV.unitInt ha (ae_restrict_of_ae hb)) hA,integral_neg]
    exact congrArg Neg.neg (e.toLinearIsometry.integral_comp_comm σ)

lemma gradientUnique (ho : IsOpen Ω) {u : E n → ℝ}
    {D D' : LocalVectorMeasure Ω (E n)} (hg : RepresentsGradient Ω u D)
    (hg' : RepresentsGradient Ω u D') : D = D' := by
  obtain ⟨m,hm,he⟩ := dualGradient ho hg.1 D hg
  obtain ⟨m',hm',he'⟩ := dualGradient ho hg.1 D' hg'
  have R := representation ho (k := 1) (by decide) (BV.L ho hg.1)
  have eq := (R.1.mp (R.2 m hm).1).unique hm hm'
  subst m'
  apply Subtype.ext
  funext W
  apply VectorMeasure.ext
  intro A hA
  exact (InnerProductSpace.toDual ℝ (E n)).injective
    (neg_injective ((he W A hA).symm.trans (he' W A hA)))

lemma independence (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν)
    (ν' : Ω → E n) (hp' : IsOutwardPolar s μ ν') :
    reducedBoundary μ ν = reducedBoundary μ ν' ∧ reducedNormal μ ν = reducedNormal μ ν' := by
  haveI := ho.locallyCompactSpace
  obtain ⟨_,_,D,hD,_,h⟩ := hp
  obtain ⟨_,_,D',hD',_,h'⟩ := hp'
  have eq := gradientUnique ho hD hD'
  subst D'
  have he (x : E n) (hx : x ∈ Ω) :
      polarAverage μ ν x =ᶠ[𝓝[>] 0] polarAverage μ ν' x := by
    let y : Ω := ⟨x,hx⟩
    obtain ⟨U,hU,hs,hc⟩ := exists_isOpen_superset_and_isCompact_closure
      (isCompact_singleton (x := y))
    let W : RCOpen Ω := ⟨U,hU,hc⟩
    obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp hU y (hs (mem_singleton y))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with r hr
    let A : Set Ω := Subtype.val ⁻¹' ball x r
    have hA : MeasurableSet A := measurable_subtype_coe measurableSet_ball
    have hsub : A ⊆ W.val := (ball_subset_ball (le_of_lt (show r < d from hr)) : ball y r ⊆ ball y d).trans hb
    have ei := neg_injective ((h W A hA).symm.trans (h' W A hA))
    rw [inter_eq_left.mpr hsub] at ei
    exact congrArg ((μ A).toReal⁻¹ • ·) ei
  have eB : reducedBoundary μ ν = reducedBoundary μ ν' := by
    ext x
    constructor
    · rintro ⟨⟨hx,hs⟩,v,ht,hv⟩
      exact ⟨⟨hx,hs⟩,v,ht.congr' (he x hx),hv⟩
    · rintro ⟨⟨hx,hs⟩,v,ht,hv⟩
      exact ⟨⟨hx,hs⟩,v,ht.congr' (he x hx).symm,hv⟩
  refine ⟨eB,funext fun x => ?_⟩
  unfold reducedNormal
  rw [← eB]
  split
  · next hx =>
      obtain ⟨v,ht,_⟩ := hx.2
      rw [ht.limUnder_eq,(ht.congr' (he x hx.1.choose)).limUnder_eq]
  · rfl

end Reduced

theorem reducedBorel : reducedBorelSpec := by
  intro n Ω s ho hs μ ν hp
  haveI := ho.locallyCompactSpace
  haveI : IsLocallyFiniteMeasure μ := by
    obtain ⟨_,_,D,_,rfl,_⟩ := hp
    exact D.variation_radon.2.1
  obtain ⟨hB,hN⟩ := Reduced.borelResult ho hp.1 hp.2.1
  obtain ⟨hc,hp'⟩ := Reduced.complement ho hs hp
  refine ⟨hB,hN,Reduced.independence ho hp,hc,hp',fun x hx r hr hb =>
    ⟨Reduced.phase ho hp x hx r hr hb,?_⟩⟩
  exact (Reduced.phase ho hp' x hx r hr hb).trans_le
    (measure_mono fun y hy => ⟨hy.2,hy.1.2⟩)

end A056
