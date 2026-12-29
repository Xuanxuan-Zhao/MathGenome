import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterSurface
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FineMassContent

import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ReducedGraphs
noncomputable section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal MeasureTheory RealInnerProductSpace CompactlySupported
namespace A056
namespace Surface
variable {n d : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}
  {M : Measure (E n)} {S U : Set (E n)}

lemma cover (ho : IsOpen Ω) :
    ∃ V : ℕ → Set (E n), (⋃ i, V i) = Ω ∧
      ∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ closure (V i) ⊆ Ω := by
  have := ho.locallyCompactSpace
  let K := CompactExhaustion.choice Ω
  choose V hv hk hsub hc using fun i => exists_open_between_and_isCompact_closure
    ((K.isCompact i).image continuous_subtype_val) ho (image_subset_iff.mpr fun x _ => x.property)
  refine ⟨V,Subset.antisymm (iUnion_subset fun i => subset_closure.trans (hsub i)) ?_,
    fun i => ⟨hv i,hc i,hsub i⟩⟩
  intro x hx
  obtain ⟨i,hi⟩ := K.exists_mem ⟨x,hx⟩
  exact mem_iUnion.mpr ⟨i,hk i ⟨_,hi,rfl⟩⟩

lemma finite [IsLocallyFiniteMeasure μ] (ho : IsOpen Ω)
    (hc : IsCompact (closure U)) (hu : closure U ⊆ Ω) :
    μ.map Subtype.val U < ∞ := by
  refine lt_of_le_of_lt (measure_mono subset_closure) ?_
  rw [Measure.map_apply measurable_subtype_coe isClosed_closure.measurableSet]
  have hp : IsCompact ((Subtype.val : Ω → E n) ⁻¹' closure U) := by
    rw [ho.isOpenEmbedding_subtypeVal.toIsEmbedding.isCompact_iff,Subtype.image_preimage_coe,
      inter_eq_right.mpr hu]
    exact hc
  exact hp.measure_lt_top

lemma small {x : E n} (hu : IsOpen U) (hx : x ∈ U) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x r ⊆ U := by
  obtain ⟨a,ha,h⟩ := isOpen_iff.mp hu x hx
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr using (ball_subset_ball hr.2.le).trans h

lemma average [IsFiniteMeasure M] {f : E n → E n} (hf : Integrable f M)
    (hd : ∀ᵐ x ∂M, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂M)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂M, Tendsto (fun r => ⨍ y in ball x r, f y ∂M) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [hd,Measure.support_mem_ae] with x h hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp := ((Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x (show 0 < r from hr))).ne'
  have ht := (measure_lt_top M (ball x r)).ne
  nth_rw 1 [← setAverage_const hp ht (f x)]
  simp_rw [setAverage_eq']
  rw [← integral_sub]
  · exact norm_integral_le_integral_norm _
  · exact (integrable_inv_smul_measure hp ht).2 hf.integrableOn
  · exact (integrable_inv_smul_measure hp ht).2 (integrableOn_const ht)

/-- Differentiate the extended polar on finite restrictions of the pushforward. -/
lemma carried [IsLocallyFiniteMeasure μ] (ho : IsOpen Ω) (hp : IsOutwardPolar s μ ν) :
    ∀ᵐ x ∂μ, x.val ∈ reducedBoundary μ ν ∧ ν x = reducedNormal μ ν x.val := by
  let m := μ.map Subtype.val
  let f := Function.extend (Subtype.val : Ω → E n) ν (fun _ => 0)
  have ef (x : Ω) : f x = ν x := Subtype.val_injective.extend_apply _ _ _
  have emb := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hf : AEMeasurable f m := emb.aemeasurable_map_iff.mpr (by
    simpa only [Function.comp_def,ef] using hp.1)
  have hn : ∀ᵐ x ∂m, ‖f x‖ ≤ 1 := emb.ae_map_iff.mpr (by
    filter_upwards [hp.2.1] with x hx using (ef x ▸ hx : ‖f x‖ = 1).le)
  have hm : ∀ᵐ x ∂m, x ∈ Ω := emb.ae_map_iff.mpr (ae_of_all _ fun x => x.property)
  have hav : ∀ᵐ x ∂m, Tendsto (fun r => ⨍ y in ball x r, f y ∂m) (𝓝[>] 0) (𝓝 (f x)) := by
    obtain ⟨V,hV,hv⟩ := cover ho
    have eq : m.restrict (⋃ i, V i) = m := by rw [hV,Measure.restrict_eq_self_of_ae_mem hm]
    suffices H : ∀ᵐ x ∂m.restrict (⋃ i, V i), Tendsto (fun r => ⨍ y in ball x r, f y ∂m)
        (𝓝[>] 0) (𝓝 (f x)) by rwa [eq] at H
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro i
    obtain ⟨hu,hc,hs⟩ := hv i
    have : IsFiniteMeasure (m.restrict (V i)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact finite ho hc hs⟩
    have hi : Integrable f (m.restrict (V i)) :=
      Integrable.of_bound hf.restrict.aestronglyMeasurable 1 (ae_restrict_of_ae hn)
    filter_upwards [average hi (ae_tendsto_ball_average_norm_sub hi.locallyIntegrable),ae_restrict_mem hu.measurableSet]
      with x ht hx
    apply ht.congr'
    filter_upwards [small hu hx] with r hr
    rw [setAverage_eq,setAverage_eq,Measure.restrict_restrict_of_subset hr,
      measureReal_def,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hr]
    rfl
  filter_upwards [emb.ae_map_iff.mp hav,Measure.support_mem_ae,hp.2.1] with x hx hsup hnorm
  have ht : Tendsto (polarAverage μ ν x.val) (𝓝[>] 0) (𝓝 (ν x)) := by
    rw [← ef]
    apply hx.congr'
    filter_upwards with r
    simp only [setAverage_eq,measureReal_def,m,emb.setIntegral_map,ef,
      Measure.map_apply measurable_subtype_coe measurableSet_ball,polarAverage]
  have hr : x.val ∈ reducedBoundary μ ν := ⟨⟨x.property,hsup⟩,ν x,ht,hnorm⟩
  exact ⟨hr,by rw [reducedNormal,ite_eq_left hr,ht.limUnder_eq]⟩

/-- Test the restricted measure on closures, so even arbitrary strata suffice. -/
lemma uniform (M : Measure (E n)) {C δ : ℝ} (hc : 0 < C) (hδ : 0 < δ)
    (h : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < δ →
      M (ball x r) ≤ ENNReal.ofReal (C * r ^ d)) :
    M.restrict S ≪ μH[(d : ℝ)] := by
  have bound : (ENNReal.ofReal C)⁻¹ • M.restrict S ≤ μH[(d : ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (δ/2)) (by positivity)
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.rpow_natCast,
      ENNReal.inv_mul_le_iff (by positivity) ENNReal.ofReal_ne_top]
    refine (measure_mono (subset_closure (s := A))).trans ?_
    rw [Measure.restrict_apply isClosed_closure.measurableSet]
    rcases (closure A ∩ S).eq_empty_or_nonempty with he|⟨x,hx,hxs⟩
    · simp [he]
    have ht := hA.trans_lt ENNReal.ofReal_lt_top
    have hd : diam A < δ := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hA).trans_lt
      (by rw [ENNReal.toReal_ofReal (by positivity)]; linarith)
    have t : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r^d)) (𝓝[>] (diam A))
        (𝓝 (ENNReal.ofReal (C * diam A ^ d))) :=
      ENNReal.tendsto_ofReal ((show Continuous (fun r : ℝ => C*r^d) by fun_prop).continuousWithinAt)
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow diam_nonneg, diam,
      ENNReal.ofReal_toReal ht.ne] at t
    apply ge_of_tendsto t
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    refine (measure_mono ?_).trans (h x hxs r (diam_nonneg.trans_lt hr.1) hr.2)
    intro y hy
    exact lt_of_le_of_lt (show dist y x ≤ diam A by
      rw [← ediam_closure A] at ht
      simpa [diam,ediam_closure,← dist_edist] using ENNReal.toReal_mono ht.ne
        (edist_le_ediam_of_mem hy.1 hx)) hr.1
  intro A hA
  have t := (bound A).trans_eq hA
  rw [Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at t
  exact t.resolve_left (by simp)

/-- Sort centers by the scale below which the growth bound holds. -/
lemma absolute {C : ℝ} (hc : 0 < C) (hs : MeasurableSet S)
    (ha : ∀ᵐ x ∂M, x ∈ S)
    (h : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ), M (ball x r) ≤ ENNReal.ofReal (C * r ^ d)) :
    M ≪ (H d).restrict S := by
  let A (i : ℕ) := {x | ∀ r : ℝ, 0 < r → r < 1 / (i + 1 : ℝ) →
      M (ball x r) ≤ ENNReal.ofReal (C * r ^ d)}
  have cover : S ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x hx)
    obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (show 0 < δ from hδ))).exists
    exact mem_iUnion.mpr ⟨i,fun r hr hr' => he ⟨hr,hr'.trans hi⟩⟩
  intro B hb
  rw [Measure.restrict_apply' hs,H,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hb
  have hz := hb.resolve_left (c_pos _).ne'
  have e : M B = M (B ∩ S) := by
    exact (congrArg (fun m : Measure (E n) => m B)
      (Measure.restrict_eq_self_of_ae_mem ha)).symm.trans (Measure.restrict_apply' hs)
  rw [e]
  refine measure_mono_null (t := ⋃ i, (B ∩ S) ∩ A i) ?_ (measure_iUnion_null fun i =>
    le_zero_iff.mp ((Measure.le_restrict_apply _ _).trans_eq
      (uniform (S := A i) M hc (by positivity : 0 < 1 / (i + 1 : ℝ))
        (fun _ hx => hx) hz)))
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx.2)
  exact mem_iUnion.mpr ⟨i,hx,hi⟩

lemma ratio {x : E n} {N : Measure (E n)} (hm : hasDensity d M x 1)
    (hn : hasDensity d N x 1) :
    Tendsto (fun r => M (ball x r) / N (ball x r)) (𝓝[>] 0) (𝓝 1) := by
  have h := ENNReal.Tendsto.div hm (Or.inl one_ne_zero) hn (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let a := ω d * ENNReal.ofReal r ^ d
  have h0 : a ≠ 0 := mul_ne_zero (ω_pos _).ne' (by positivity)
  have ht : a ≠ ∞ := ENNReal.mul_ne_top (ω_lt_top _).ne (by finiteness)
  change M _ / a / (N _ / a) = _
  simp only [div_eq_mul_inv,ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr h0))
    (Or.inr (ENNReal.inv_ne_zero.mpr ht)),inv_inv]
  rw [mul_comm (N _)⁻¹ a,← mul_assoc, ENNReal.inv_mul_cancel_right h0 ht]

lemma lower (hd : ∀ x ∈ S, hasDensity d M x 1) (hs : S ⊆ U) (hu : IsOpen U)
    (hf : M U < ∞) :
    H d S < ∞ := by
  have hb := half_pos (ENNReal.toReal_pos (ω_pos d).ne' (ω_lt_top d).ne)
  refine lt_of_le_of_lt (fineMassContent (μ := M) hb hs hu ?_) (ENNReal.div_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (c_lt_top _) (by finiteness)) hf).ne
    (ENNReal.ofReal_pos.mpr hb).ne')
  intro x hx ε hε
  obtain ⟨r,hr,he⟩ := (Eventually.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hε))
    ((hd x hx).eventually (lt_mem_nhds ENNReal.one_half_lt_one))).exists
  refine ⟨r,hr.1,hr.2,?_⟩
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_toReal (ω_lt_top _).ne,ENNReal.ofReal_ofNat,div_eq_mul_inv,
    mul_comm (ω d),mul_assoc]
  exact ENNReal.mul_le_of_le_div (le_of_lt he)

lemma piece (hr : CountablyRectifiable d S) : CountablyRectifiable d (U ∩ S) := by
  obtain ⟨D,f,hf,he⟩ := hr
  exact ⟨D,f,hf,measure_mono_null (sdiff_subset_sdiff_left inter_subset_right) he⟩

/-- Both normalized open-ball masses tend to one almost everywhere for the
restricted surface measure. Their quotient identifies the RN derivative. -/
lemma localEq (hs : MeasurableSet S) (hu : IsOpen U)
    (hm : M U < ∞) (hh : H d (U ∩ S) < ∞)
    (ha : M ≪ (H d).restrict S)
    (hd : ∀ x ∈ S, hasDensity d M x 1)
    (he : ∀ᵐ x ∂(H d).restrict (U ∩ S), hasSetDensity d (U ∩ S) x 1) :
    M.restrict U = ((H d).restrict S).restrict U := by
  have hac := ha.restrict U
  rw [Measure.restrict_restrict hu.measurableSet] at hac ⊢
  have : IsFiniteMeasure (M.restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure ((H d).restrict (U ∩ S)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  apply (Measure.rnDeriv_eq_one_iff_eq hac).mp
  filter_upwards [ae_tendsto_ball_rnDeriv (M.restrict U) ((H d).restrict (U ∩ S)),he,
    ae_restrict_mem (hu.measurableSet.inter hs)] with x hr hx h
  apply tendsto_nhds_unique hr
  apply ratio (d := d)
  · apply (hd x h.2).congr'
    filter_upwards [small hu h.1] with r hsub
    rw [densityRatio,densityRatio,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hsub]
  · apply hx.congr'
    filter_upwards with r
    rw [densityRatio,setDensityRatio,Measure.restrict_apply measurableSet_ball,inter_comm]

lemma localTest {x : E n} {N : Measure (E n)} (hu : IsOpen U) (hx : x ∈ U)
    (ht : A056.VaguelyConverges (𝓝[>] 0) (blowUp d M x) N) :
    tendstoOnCompactTests (blowUp d (M.restrict U) x) (𝓝[>] 0) N := by
  intro f hf hc
  apply (ht ⟨⟨f,hf⟩,hc⟩).congr'
  filter_upwards [PerimeterScaling.expanding hu hx _ hc.isCompact,self_mem_nhdsWithin] with r h hr
  have hm : Measurable (η x r) := (PerimeterScaling.zoom x hr).measurable
  change (∫ y, f y ∂blowUp d M x r) = _
  rw [blowUp,blowUp,integral_smul_measure,integral_smul_measure,
    integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  congr 1
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  by_contra hne
  obtain ⟨z,hz,he⟩ := h (subset_tsupport f (show η x r y ∈ Function.support f from hne))
  exact hy ((PerimeterScaling.zoom x hr).injective he ▸ hz)

lemma cone {x : E n} (hs : MeasurableSet S) (hu : IsOpen U) (hx : x ∈ U)
    (hm : M = (H d).restrict S) (hd : 1 ≤ d) (Q : G n d) (a : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), M.restrict U (ball x r \ X x Q a) =
      H d ((S ∩ ball x r) \ (X x Q a ∪ {x})) := by
  have hz : H d ({x} : Set (E n)) = 0 := by
    have := Measure.nullSingletonClass_hausdorff (E n) (show 0 < (d : ℝ) by exact_mod_cast hd)
    rw [H,Measure.smul_apply,measure_singleton,smul_zero]
  filter_upwards [small hu hx] with r h
  rw [hm,Measure.restrict_apply' hu.measurableSet,
    inter_eq_left.mpr (sdiff_subset.trans h),Measure.restrict_apply' hs,
    show (S ∩ ball x r) \ (X x Q a ∪ {x}) =
      ((ball x r \ X x Q a) ∩ S) \ {x} by ext; simp; tauto,measure_sdiff_null hz]

/-- The plane limit at a reduced point identifies the tangent using only
the measure on a relatively compact neighborhood. -/
lemma tangent {x e : E n} (hn : 2 ≤ n) (hs : MeasurableSet S)
    (hu : IsOpen U) (hx : x ∈ U) (hf : M U < ∞)
    (hm : M = (H (n-1 : ℕ)).restrict S) (he : ‖e‖ = 1)
    (ht : A056.VaguelyConverges (𝓝[>] 0) (blowUp (n-1) M x)
      ((H (n-1 : ℕ)).restrict {z : E n | ⟪z,e⟫ = 0})) :
    ∃ P : G n (n-1), HasApproxTangent S x P ∧
      (planeSubspace P : Set (E n)) = {z | ⟪z,e⟫ = 0} ∧
      ∀ Q : G n (n-1), HasApproxTangent S x Q → Q = P := by
  have hd : 1 ≤ n-1 := by omega
  have : IsFiniteMeasure (M.restrict U) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hnz : e ≠ 0 := by intro h; simp [h] at he
  have hdim : Module.finrank ℝ (ℝ ∙ e)ᗮ = n-1 := by
    have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hnz,finrank_euclideanSpace_fin,add_comm] at h
    exact Nat.eq_sub_of_add_eq h
  obtain ⟨P,hP⟩ := plane_exists _ hdim
  have eq : (planeSubspace P : Set (E n)) = {z | ⟪z,e⟫ = 0} := by
    rw [hP]
    ext z
    exact Submodule.mem_orthogonal_singleton_iff_inner_left
  have hg : FlatProof.Good (M.restrict U) x P := by
    unfold FlatProof.Good
    rw [eq]
    exact localTest hu hx ht
  obtain ⟨den,hcone,uniq⟩ := FlatProof.consequences hd (by omega) hg
  have dc : hasSetDensity (n-1) S x 1 := by
    apply den.congr'
    filter_upwards [small hu hx] with r hr
    rw [densityRatio,setDensityRatio,Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hr,hm,Measure.restrict_apply measurableSet_ball,inter_comm]
  refine ⟨P,⟨?_,?_⟩,eq,?_⟩
  · unfold hasSetDensity at dc
    rw [setUpperDensity,dc.limsup_eq]
    exact one_pos
  · intro a ha
    apply (hcone a ha).congr'
    filter_upwards [cone hs hu hx hm hd P a] with r hr
    rw [hr]
  · intro Q hQ
    apply uniq Q
    intro a ha _
    apply (hQ.2 a ha).congr'
    filter_upwards [cone hs hu hx hm hd Q a] with r hr
    rw [hr]

end Surface
open Surface

theorem perimeterSurface_conditional (graphs : reducedGraphsSpec) : perimeterSurfaceSpec := by
  intro n hn Ω s ho hs μ ν hp
  have : NeZero n := ⟨by omega⟩
  have := ho.locallyCompactSpace
  have : IsLocallyFiniteMeasure μ := (PerimeterLimit.radon ho hp).2.1
  let M := μ.map Subtype.val
  let S := reducedBoundary μ ν
  let d := n-1
  have hd : 1 ≤ d := by unfold d; omega
  have hS : MeasurableSet S := (reducedBorel ho hs hp).1
  have hsub : S ⊆ Ω := fun _ hx => hx.1.choose
  have hrect : CountablyRectifiable d S := (graphs hn ho hs hp).1
  have hpol := carried ho hp
  have ha : ∀ᵐ x ∂M, x ∈ S :=
    (MeasurableEmbedding.subtype_coe ho.measurableSet).ae_map_iff.mpr
      (hpol.mono fun _ hx => hx.1)
  have den : ∀ x ∈ S, hasDensity d M x 1 :=
    fun x hx => (perimeterBlowup ho hs hp x hx).2.2.2.1
  have hf : ∀ K : Set (E n), IsCompact K → K ⊆ Ω → H d (S ∩ K) < ∞ := by
    intro K hk hK
    obtain ⟨U,hu,hku,hus,hc⟩ := exists_open_between_and_isCompact_closure hk ho hK
    exact lower (fun x hx => den x hx.1) (inter_subset_right.trans hku) hu
      (Surface.finite ho hc hus)
  obtain ⟨_,C,_,hC,hbound⟩ := sphericalFlux n hn
  have hac : M ≪ (H d).restrict S := by
    apply absolute hC hS ha
    intro x hx
    filter_upwards [hbound ho hs hp x hx] with r hr
    rw [show M = μ.map Subtype.val from rfl,Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact hr.2.2
  obtain ⟨V,hV,hv⟩ := cover ho
  have heq : M = (H d).restrict S := by
    have loc : M.restrict (⋃ i, V i) = ((H d).restrict S).restrict (⋃ i, V i) := by
      apply Measure.restrict_iUnion_congr.mpr
      intro i
      obtain ⟨hu,hc,hΩ⟩ := hv i
      have hh : H d (V i ∩ S) < ∞ := by
        rw [inter_comm]
        exact lt_of_le_of_lt (measure_mono (inter_subset_inter_right _ subset_closure))
          (hf _ hc hΩ)
      have : IsFiniteMeasure ((H d).restrict (V i ∩ S)) :=
        ⟨by rwa [Measure.restrict_apply_univ]⟩
      obtain ⟨T,_,ht,_⟩ := flatBlowup hd (Nat.sub_le n 1)
        (hu.measurableSet.inter hS).nullMeasurableSet (piece hrect) inferInstance
      exact localEq hS hu (Surface.finite ho hc hΩ) hh hac den (ht.mono fun _ h => h.2.1)
    rw [hV,Measure.restrict_eq_self_of_ae_mem (ha.mono fun _ h => hsub h),
      Measure.restrict_restrict ho.measurableSet,inter_eq_right.mpr hsub] at loc
    exact loc
  refine ⟨hpol,hf,hac,heq,?_⟩
  filter_upwards [ae_restrict_mem hS] with x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, V i by rw [hV]; exact hsub hx)
  obtain ⟨hu,hc,hΩ⟩ := hv i
  have he : ‖reducedNormal μ ν x‖ = 1 := by
    obtain ⟨v,t,h⟩ := hx.2
    rw [reducedNormal,ite_eq_left hx,t.limUnder_eq]
    exact h
  exact tangent hn hS hu hi (Surface.finite ho hc hΩ) heq he
    (perimeterBlowup ho hs hp x hx).2.1

end A056

theorem _root_.«A056».«perimeterSurface» : _root_.«A056».«perimeterSurfaceSpec» :=
  @_root_.«A056».«perimeterSurface_conditional» (@_root_.«A056».«reducedGraphs»)
