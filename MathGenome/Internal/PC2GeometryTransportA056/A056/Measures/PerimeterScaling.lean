import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterScaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrthogonalVolumeSplit
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
open MeasureTheory Filter Topology Set A056.BV
open scoped ENNReal RealInnerProductSpace Pointwise
namespace A056.PerimeterScaling
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}

def zoom (x : E n) {r : ℝ} (hr : 0 < r) : E n ≃ₜ E n :=
  (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))

theorem volumeScaling : PerimeterScalingSpec.volumeScaling := by
  intro n x r hr s
  have h := (measurePreserving_sub_right (euclideanVolume n) x).map_eq
  have he : MeasurableEmbedding (fun y : E n => y - x) :=
    (Homeomorph.subRight x).measurableEmbedding
  have eq := he.map_apply (euclideanVolume n) ((fun y => y - x) '' s)
  rw [h, he.injective.preimage_image] at eq
  unfold η
  rw [show (fun y => r⁻¹ • (y - x)) '' s = r⁻¹ • ((fun y => y - x) '' s) from
    (Set.image_image (fun z : E n => r⁻¹ • z) (fun y => y - x) s).symm,
    Measure.addHaar_smul_of_nonneg _ (inv_pos.mpr hr).le, eq]
  simp [E, ENNReal.ofReal_inv_of_pos (pow_pos hr n), ENNReal.ofReal_pow hr.le]

theorem expanding : PerimeterScalingSpec.expanding := by
  intro n Ω ho x hx K hk
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball 0
  have ht : Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using t.mul_const R
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hd)] with r hr h
  change 0 < r at hr
  intro y hy
  refine ⟨r • y + x, hb ?_, by simp [η, inv_smul_smul₀ hr.ne']⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr]
  exact lt_trans (mul_lt_mul_of_pos_left (by simpa using hR hy : ‖y‖ < R) hr) h

lemma charLoc (hs : NullMeasurableSet s (euclideanVolume n)) :
    L1Loc Ω (characteristic s) := by
  intro K hk _
  haveI : IsFiniteMeasure ((euclideanVolume n).restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  exact (integrable_const (1 : ℝ)).indicator₀ (hs.mono_ac Measure.restrict_le_self.absolutelyContinuous)

def Flux (s : Set (E n)) (μ : Measure Ω) (ν : Ω → E n) : Prop :=
  ∀ X, IsBVTest Ω X → action (characteristic s) X = ∫ y, ⟪X y.val, ν y⟫ ∂μ

lemma outward_iff (ho : IsOpen Ω) (hs : NullMeasurableSet s (euclideanVolume n))
    (hm : IsRadon μ) (ha : AEMeasurable ν μ) (hu : ∀ᵐ y ∂μ, ‖ν y‖ = 1) :
    IsOutwardPolar s μ ν ↔ Flux s μ ν := by
  haveI := ho.locallyCompactSpace
  haveI := hm.2.1
  let a := fun y => -ha.mk ν y
  have ma : Measurable a := ha.measurable_mk.neg
  have ea : ∀ᵐ y ∂μ, a y = -ν y := ha.ae_eq_mk.mono fun y h => congrArg Neg.neg h.symm
  have ua : ∀ᵐ y ∂μ, ‖a y‖ = 1 := by
    filter_upwards [ea,hu] with y hy h using by rw [hy,norm_neg,h]
  have valEq (W : RCOpen Ω) (A : Set Ω) (hA : MeasurableSet A) :
      (μ.restrict W.val).withDensityᵥ a A = -(∫ y in A ∩ W.val, ν y ∂μ) := by
    haveI : IsFiniteMeasure (μ.restrict W.val) :=
      isFiniteMeasure_restrict.mpr (measure_mono subset_closure |>.trans_lt
        W.property.2.measure_lt_top).ne
    rw [withDensityᵥ_apply (unitInt ma (ae_restrict_of_ae ua)) hA,
      Measure.restrict_restrict hA, ← integral_neg]
    exact integral_congr_ae (ae_restrict_of_ae ea)
  have pair (D : LocalVectorMeasure Ω (E n)) (hd : D.variation = μ)
      (hp : ∀ W, D.val W = (μ.restrict W.val).withDensityᵥ a)
      (X) (hX : IsBVTest Ω X) (W : RCOpen Ω)
      (hw : (Subtype.val ⁻¹' tsupport X : Set Ω) ⊆ W.val) :
      (∫ᵛ y, X y.val ∂[innerSL ℝ; D.val W]) = -(∫ y, ⟪X y.val, ν y⟫ ∂μ) := by
    let f := testOf ho hX
    have hf : tsupport f.val ⊆ W.val := by
      change tsupport (fun y : Ω => X y) ⊆ _
      rw [suppEq ho]
      exact hw
    change (∫ᵛ y, f.val y ∂[innerSL ℝ; D.val W]) = _
    rw [← hd] at ua hp
    rw [polarPair ma ua hp f.val W hf,hd,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ea] with y hy
    change ⟪X y.val, a y⟫ = _
    rw [hy,inner_neg_right]
  constructor
  · rintro ⟨_,_,D,hg,hd,hp⟩ X hX
    have eq (W) : D.val W = (μ.restrict W.val).withDensityᵥ a := by
      ext1 A hA
      exact (hp W A hA).trans (valEq W A hA).symm
    obtain ⟨U,hU,hsub,hc⟩ := exists_isOpen_superset_and_isCompact_closure
      (testOf ho hX).val.hasCompactSupport.isCompact
    change tsupport (fun y : Ω => X y) ⊆ U at hsub
    rw [suppEq ho] at hsub
    let W : RCOpen Ω := ⟨U,hU,hc⟩
    have H := hg.2 X hX W hsub
    rw [pair D hd.symm eq X hX W hsub, distributionalGradient, action_eq _ hX.2.2] at H
    exact neg_injective H.symm
  · intro h
    obtain ⟨D,hd,hp⟩ := unitDensity ho hm ma ua
    refine ⟨ha,hu,D,⟨charLoc hs,?_⟩,hd.symm,fun W A hA => by rw [hp,valEq W A hA]⟩
    intro X hX W hw
    rw [pair D hd hp X hX W hw,distributionalGradient,action_eq _ hX.2.2,h X hX]

lemma consequences (ho : IsOpen Ω) (hs : s ⊆ Ω)
    (hn : NullMeasurableSet s (euclideanVolume n)) (h : IsOutwardPolar s μ ν) :
    HasLocallyFinitePerimeter Ω s ∧ IsPerimeterMeasure s μ := by
  obtain ⟨_,_,D,hg,hd,_⟩ := h
  exact ⟨⟨hs,hn,(bvVariation_theorem ho hg.1).1.mpr ⟨D,hg⟩⟩,D,hg,hd⟩

lemma pullTest (x : E n) {r : ℝ} (hr : 0 < r) {X : E n → E n}
    (hX : IsBVTest (zoom x hr '' Ω) X) : IsBVTest Ω (X ∘ zoom x hr) := by
  let f := zoom x hr
  have eq : tsupport (X ∘ f) = f ⁻¹' tsupport X := (f.preimage_closure (Function.support X)).symm
  refine ⟨hX.1.comp (show ContDiff ℝ 1 (η x r) by unfold η; fun_prop), ?_, ?_⟩
  · change IsCompact (tsupport (X ∘ f))
    rw [eq,← f.image_symm]
    exact hX.2.1.isCompact.image f.symm.continuous
  · rw [eq]
    exact (preimage_mono hX.2.2).trans (f.injective.preimage_image Ω).subset

lemma divPull (x : E n) {r : ℝ} (hr : 0 < r) {X : E n → E n}
    (hX : ContDiff ℝ 1 X) (y : E n) :
    divergence (X ∘ zoom x hr) y = r⁻¹ * divergence X (zoom x hr y) := by
  have hd : HasFDerivAt (zoom x hr) (r⁻¹ • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
  have eq := ((hX.differentiable one_ne_zero _).hasFDerivAt.comp y hd).fderiv
  unfold divergence
  rw [eq,← smul_eq_mul,← map_smul]
  congr 1
  ext1 v
  simp

lemma mappedVolume (x : E n) {r : ℝ} (hr : 0 < r) :
    (euclideanVolume n).map (zoom x hr).symm =
      (ENNReal.ofReal r ^ n)⁻¹ • euclideanVolume n := by
  ext1 A _
  rw [(zoom x hr).symm.measurableEmbedding.map_apply, Homeomorph.preimage_symm]
  exact volumeScaling x hr A

lemma actionPull [NeZero n] (x : E n) {r : ℝ} (hr : 0 < r) (s : Set (E n))
    {X : E n → E n} (hX : ContDiff ℝ 1 X) :
    action (characteristic (zoom x hr '' s)) X =
    ((ENNReal.ofReal r ^ (n-1))⁻¹).toReal * action (characteristic s) (X ∘ zoom x hr) := by
  let f := zoom x hr
  let g := fun z => characteristic (f '' s) z * divergence X z
  have eq := f.symm.measurableEmbedding.integral_map (μ := euclideanVolume n) (g ∘ f)
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at eq
  rw [mappedVolume x hr,integral_smul_measure,smul_eq_mul] at eq
  have h (y) : characteristic s y * divergence (X ∘ f) y = r⁻¹ * (g ∘ f) y := by
    have he : characteristic (f '' s) (f y) = characteristic s y := by
      have hi : f y ∈ f '' s ↔ y ∈ s := f.injective.mem_set_image
      by_cases hy : y ∈ s
      · rw [characteristic,characteristic,indicator_of_mem (hi.mpr hy),indicator_of_mem hy]
      · rw [characteristic,characteristic,indicator_of_notMem (mt hi.mp hy),indicator_of_notMem hy]
    rw [divPull x hr hX]
    simp only [Function.comp_apply,g,he]
    ring
  unfold action
  rw [← eq]
  rw [show (fun y => characteristic s y * divergence (X ∘ zoom x hr) y) = (fun y => r⁻¹ * (g ∘ f) y) from funext h]
  rw [integral_const_mul,← mul_assoc,ENNReal.toReal_inv,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ← mul_inv,← pow_succ,Nat.sub_add_cancel (NeZero.one_le)]
  rfl

theorem scaling : PerimeterScalingSpec.scaling := by
  intro n hn Ω s ho hs μ ν hp x _ r hr
  let f := zoom x hr
  let F := f.image Ω
  let c := (ENNReal.ofReal r ^ (n - 1))⁻¹
  let m := c • μ.map F
  let v := ν ∘ F.symm
  haveI := ho.locallyCompactSpace
  have hm : IsRadon μ := by
    obtain ⟨_,_,D,_,hd,_⟩ := hp
    rw [hd]
    exact D.variation_radon
  haveI := hm.2.1
  have hO := f.isOpenMap _ ho
  haveI := hO.locallyCompactSpace
  have hrm : IsRadon m := by
    haveI : IsLocallyFiniteMeasure m := by
      constructor
      intro y
      obtain ⟨t,ht,hy,hc⟩ := exists_isOpen_mem_isCompact_closure y
      refine ⟨t,ht.mem_nhds hy,?_⟩
      rw [show m = c • μ.map F from rfl,Measure.smul_apply,smul_eq_mul,
        F.measurableEmbedding.map_apply,← F.image_symm]
      exact ENNReal.mul_lt_top (by simp [c]; positivity) ((measure_mono (image_mono subset_closure)).trans_lt
        (hc.image F.symm.continuous).measure_lt_top)
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hns : NullMeasurableSet (f '' s) (euclideanVolume n) := by
    rw [f.image_eq_preimage_symm]
    apply hs.2.1.preimage
    refine ⟨f.symm.measurable,?_⟩
    rw [mappedVolume x hr]
    intro A hA
    simp [hA]
  have hv (y : Ω) : v (F y) = ν y := by simp [v]
  have ha : AEMeasurable v m := by
    apply AEMeasurable.smul_measure
    rw [F.measurableEmbedding.aemeasurable_map_iff,show v ∘ F = ν from funext hv]
    exact hp.1
  have hu : ∀ᵐ y ∂m, ‖v y‖ = 1 := by
    apply Measure.ae_smul_measure
    rw [F.measurableEmbedding.ae_map_iff]
    simpa only [hv] using hp.2.1
  have H : IsOutwardPolar (f '' s) m v := by
    apply (outward_iff hO hns hrm ha hu).mpr
    intro X hX
    have a := (outward_iff ho hs.2.1 hm hp.1 hp.2.1).mp hp _ (pullTest x hr hX)
    rw [actionPull x hr s hX.1,a,show m = c • μ.map F from rfl,integral_smul_measure,
      F.measurableEmbedding.integral_map]
    simp only [hv]
    rfl
  have h := consequences hO (image_mono hs.1) hns H
  exact ⟨hO,h.1,h.2,v,H,hv⟩

open scoped InnerProductSpace
variable {e : E n} {X : E n → E n}

def lower (e : E n) := {z : E n | ⟪z,e⟫ < 0}

lemma lowerMeas (e : E n) : MeasurableSet (lower e) :=
  (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet

def component (e v : E n) (X : E n → E n) :=
  (lower e).indicator (fun z => ⟪v, fderiv ℝ X z v⟫)

lemma compInt (h : IsBVTest univ X) (e v : E n) :
    Integrable (component e v X) := by
  have hc := (h.1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  apply Integrable.indicator _ (lowerMeas e)
  exact (continuous_const.inner hc).integrable_of_hasCompactSupport
    ((h.2.1.fderiv_apply ℝ v).comp_left (g := fun w => ⟪v,w⟫) (inner_zero_right _))

lemma tangent (h : IsBVTest univ X) {v : E n} (hv : ⟪v,e⟫ = 0) :
    (∫ z, component e v X z) = 0 := by
  let f := (lower e).indicator (fun _ => v)
  have eq (Y : E n → E n) : (fun z => innerSL ℝ (f z) (Y z)) =
      (lower e).indicator (fun z => ⟪v,Y z⟫) := by
    ext z
    by_cases hz : z ∈ lower e <;> simp [f,hz]
  have hf (z : E n) : HasLineDerivAt ℝ f 0 z v := by
    unfold HasLineDerivAt
    have eq' : (fun t : ℝ => f (z + t • v)) = fun _ => f z := by
      ext t
      simp [f,indicator,lower,inner_add_left,real_inner_smul_left,hv]
    rw [eq']
    exact hasDerivAt_const _ _
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (B := innerSL ℝ) (f := f) (f' := fun _ => 0)
    (g := X) (g' := fun z => fderiv ℝ X z v) (v := v)
    (by simp) (by rw [eq]; exact compInt h e v) (by
      rw [eq]
      apply Integrable.indicator _ (lowerMeas e)
      exact (continuous_const.inner h.1.continuous).integrable_of_hasCompactSupport
        (h.2.1.comp_left (g := fun w => ⟪v,w⟫) (inner_zero_right _)))
    (fun z _ => hf z) (fun z _ =>
      (h.1.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt v)
  rw [eq] at H
  simpa [component] using H

lemma reduceTrace (he : ‖e‖ = 1) (h : IsBVTest univ X) :
    action (characteristic (lower e)) X = ∫ z, component e e X z := by
  classical
  have ht : Orthonormal ℝ (Subtype.val : ↥({e} : Set (E n)) → E n) := by
    rw [orthonormal_subsingleton_iff]
    rintro ⟨y,hy⟩
    exact (congrArg norm (mem_singleton_iff.mp hy)).trans he
  obtain ⟨u,b,hs,hb⟩ := ht.exists_orthonormalBasis_extension
  let j : ↥u := ⟨e,hs (mem_singleton e)⟩
  have hj : b j = e := congrFun hb j
  have eq (z) : characteristic (lower e) z * divergence X z =
      ∑ i, component e (b i) X z := by
    unfold divergence
    rw [LinearMap.trace_eq_sum_inner _ b]
    by_cases hz : z ∈ lower e <;> simp [characteristic,component,hz]
  unfold action
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => compInt h e (b i)),Finset.sum_eq_single j]
  · rw [hj]
  · intro i _ hi
    exact tangent h (hj ▸ b.orthonormal.2 hi)
  · simp

lemma axial (he : ‖e‖ = 1) (h : IsBVTest univ X) (y : E n) (hy : ⟪y,e⟫ = 0) :
    (∫ t : ℝ, component e e X (y + t • e)) = ⟪X y,e⟫ := by
  let p := fun t : ℝ => y + t • e
  let g := fun t => ⟪e,X (p t)⟫
  have hc : ContDiff ℝ 1 g := contDiff_const.inner ℝ (h.1.comp (by unfold p; fun_prop))
  have hi : Isometry p := (isometry_add_left y).comp
    (LinearIsometry.toSpanSingleton ℝ (E n) he).isometry
  have hk : HasCompactSupport g :=
    (h.2.1.comp_isClosedEmbedding hi.isClosedEmbedding).comp_left
      (g := fun w => ⟪e,w⟫) (inner_zero_right _)
  have hd (t : ℝ) : deriv g t = ⟪e,fderiv ℝ X (p t) e⟫ := by
    have dp : HasDerivAt p e t := by
      simpa [p] using (((hasDerivAt_id' t).smul_const e).const_add y)
    have dx := (h.1.differentiable one_ne_zero (p t)).hasFDerivAt.comp_hasDerivAt t dp
    simpa [g] using ((hasDerivAt_const t e).inner ℝ dx).deriv
  calc
    _ = ∫ t : ℝ, (Iic (0 : ℝ)).indicator (deriv g) t := by
      apply integral_congr_ae
      have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
      filter_upwards [hn] with t ht
      have hh : p t ∈ lower e ↔ t ≤ 0 := by
        simp [p,lower,inner_add_left,real_inner_smul_left,hy,he,
          le_iff_lt_or_eq,ht]
      change (lower e).indicator _ (p t) = _
      by_cases ht' : t ≤ 0
      · rw [indicator_of_mem (hh.mpr ht'), indicator_of_mem (mem_Iic.mpr ht'),hd]
      · rw [indicator_of_notMem (mt hh.mp ht'),indicator_of_notMem (mt mem_Iic.mp ht')]
    _ = _ := by
      rw [integral_indicator measurableSet_Iic,HasCompactSupport.integral_Iic_deriv_eq hc hk]
      simp [g,p,real_inner_comm]

lemma planeLaw (V : Submodule ℝ (E n)) :
    (volume : Measure V).map Subtype.val =
      (H (Module.finrank ℝ V : ℝ)).restrict (V : Set (E n)) := by
  let d := Module.finrank ℝ V
  let L : E d ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ V).repr.symm
  let f := (V.subtypeₗᵢ.comp L.toLinearIsometry).toAffineIsometry
  ext1 A hA
  rw [Measure.map_apply measurable_subtype_coe hA,Measure.restrict_apply hA]
  have eq : A ∩ (V : Set (E n)) = f '' (f ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨hz,hv⟩
      obtain ⟨x,hx⟩ := L.surjective ⟨z,hv⟩
      have he : f x = z := congrArg Subtype.val hx
      exact ⟨x,by rw [mem_preimage,he]; exact hz,he⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,(L x).property⟩
  rw [eq,H_affineIsometry_image f,lebesgueVolume_apply]
  exact (L.measurePreserving.measure_preimage (hA.preimage measurable_subtype_coe).nullMeasurableSet).symm

theorem halfSpace : PerimeterScalingSpec.halfSpace := by
  intro n e he
  let L := LinearIsometry.toSpanSingleton ℝ (E n) he
  let U := L.range
  let V := Uᗮ
  have eq : (V : Set (E n)) = {z : E n | ⟪z,e⟫ = 0} := by
    ext z
    change z ∈ Uᗮ ↔ ⟪z,e⟫ = 0
    rw [Submodule.mem_orthogonal']
    constructor
    · exact fun h => h e ⟨1,one_smul ℝ e⟩
    · rintro hz _ ⟨t,rfl⟩
      change ⟪z,t • e⟫ = 0
      rw [real_inner_smul_right,hz,mul_zero]
  have dim : Module.finrank ℝ V = n - 1 := by
    have h := U.finrank_add_finrank_orthogonal
    have hu : Module.finrank ℝ U = 1 := L.equivRange.symm.toLinearEquiv.finrank_eq.trans
      (Module.finrank_self ℝ)
    rw [hu,show Module.finrank ℝ (E n) = n by simp [E],add_comm] at h
    exact Nat.eq_sub_of_add_eq h
  let i : V → ↥(univ : Set (E n)) := fun y => ⟨y,trivial⟩
  have hi : Isometry i := fun _ _ => rfl
  let μ := (volume : Measure V).map i
  haveI := (isOpen_univ : IsOpen (univ : Set (E n))).locallyCompactSpace
  have hm : IsRadon μ := by
    haveI : IsLocallyFiniteMeasure μ := by
      constructor
      intro y
      obtain ⟨t,ht,hy,hc⟩ := exists_isOpen_mem_isCompact_closure y
      refine ⟨t,ht.mem_nhds hy,?_⟩
      rw [show μ = (volume : Measure V).map i from rfl,
        hi.isClosedEmbedding.measurableEmbedding.map_apply]
      exact (measure_mono (preimage_mono subset_closure)).trans_lt
        (hi.isClosedEmbedding.isCompact_preimage hc).measure_lt_top
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  have hp : IsOutwardPolar (lower e) μ (fun _ => e) := by
    apply (outward_iff isOpen_univ (lowerMeas e).nullMeasurableSet hm
      measurable_const.aemeasurable (Eventually.of_forall fun _ => he)).mpr
    intro X h
    rw [reduceTrace he h, show μ = (volume : Measure V).map i from rfl,
      hi.isClosedEmbedding.measurableEmbedding.integral_map]
    have split := (OrthogonalVolumeSplit.fubini V U U.orthogonal_orthogonal.symm
      0 (component e e X) (compInt h e e)).2.2
    rw [split]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [zero_add]
    rw [← L.equivRange.measurePreserving.integral_comp
      L.equivRange.toHomeomorph.measurableEmbedding]
    exact axial he h y (show (y : E n) ∈ {z : E n | ⟪z,e⟫ = 0} by rw [← eq]; exact y.property)
  have H := consequences isOpen_univ (subset_univ _) (lowerMeas e).nullMeasurableSet hp
  refine ⟨H.1,μ,?_,H.2,hp⟩
  rw [show μ = (volume : Measure V).map i from rfl, Measure.map_map measurable_subtype_coe
    hi.continuous.measurable]
  have h := planeLaw V
  rw [dim,eq] at h
  exact h

end A056.PerimeterScaling
