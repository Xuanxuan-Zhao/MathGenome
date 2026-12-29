import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_PERIMETER_REGULARITY
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ALLARD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_SMOOTH_GRAPH
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_BLOWUP

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_ALLARD
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
namespace A056.PerimeterRegularity
open PerimeterTransport StationaryGraph
variable {m : ℕ} {U W S s : Set (E (m+1))} {μ : Measure U} {ν : U → E (m+1)}
  {T : E (m+1) → G (m+1) m} {V : Varifold U m}

lemma unitWeight {M : Set (E (m+1))} :
    surfaceWeight m M (fun _ : U => 1) = surfaceMeasure U m M := by
  unfold surfaceWeight
  simp only [ENNReal.ofReal_one]
  exact withDensity_one

lemma ambient (h : V.Represents S (fun _ => 1) T) :
    V.ambientWeight = (H m).restrict S := by
  rw [Varifold.ambientWeight,h.weight_eq,unitWeight,surfaceMeasure,
    map_comap_subtype_coe V.property.1.measurableSet,
    Measure.restrict_restrict V.property.1.measurableSet,inter_eq_right.mpr h.1.1]

lemma localize (h : V.Represents S (fun _ => 1) T) (hv : V.Stationary)
    (ow : IsOpen W) (hw : W ⊆ U) :
    ∃ B : Varifold W m, B.Represents (S ∩ W) (fun _ => 1) T ∧ B.Stationary ∧
      B.ambientWeight = V.ambientWeight.restrict W ∧
      B.relativeSupport = V.relativeSupport ∩ W := by
  have hj := IsOpenEmbedding.of_comp (inclusion hw)
    V.property.1.isOpenEmbedding_subtypeVal ow.isOpenEmbedding_subtypeVal
  have eq : surfaceWeight m (S ∩ W) (fun _ : W => 1) = V.weight.comap (inclusion hw) := by
    rw [unitWeight,surfaceMeasure,inter_comm,← Measure.restrict_restrict ow.measurableSet,
      ← ambient h,Varifold.ambientWeight]
    have he := MeasurableEmbedding.subtype_coe ow.measurableSet
    have e : (V.weight.map Subtype.val).restrict W =
        (V.weight.comap (inclusion hw)).map Subtype.val := by
      ext A hA
      rw [Measure.restrict_apply hA,Measure.map_apply measurable_subtype_coe
        (hA.inter ow.measurableSet),Measure.map_apply measurable_subtype_coe hA,
        hj.measurableEmbedding.comap_apply]
      congr 1
      ext x
      exact ⟨fun hx => ⟨⟨x.val,hx.2⟩,hx.1,rfl⟩,by rintro ⟨z,hz,rfl⟩; exact ⟨hz,z.property⟩⟩
    rw [e,he.comap_map]
  have lf : IsLocallyFiniteMeasure (surfaceWeight m (S ∩ W) (fun _ : W => 1)) := by
    rw [eq]
    have := ow.locallyCompactSpace
    have := (GrassmannPush.weight_radon V).2.1
    have : IsFiniteMeasureOnCompacts (V.weight.comap (inclusion hw)) := by
      constructor
      intro K hk
      rw [hj.measurableEmbedding.comap_apply]
      exact (hk.image hj.continuous).measure_lt_top
    infer_instance
  have ht : HasChartTangents (S ∩ W) T := by
    obtain ⟨D,hd,hD⟩ := h.1.2.2.2.1
    refine ⟨fun i => D i ∩ W,?_,fun i => ⟨inter_subset_inter (hD i).1 Subset.rfl,
      (measure_mono inter_subset_left).trans_lt (hD i).2.1,?_⟩⟩
    · rw [← iUnion_inter]
      exact measure_mono_null (by intro y hy; exact ⟨hy.1.1,fun hz => hy.2 ⟨hz,hy.1.2⟩⟩) hd
    · exact measure_mono_null (by intro y hy; exact ⟨hy.1.1,fun hz =>
        hy.2 (localTangent ow hy.1.2 hz)⟩) (hD i).2.2
  have hr : CountablyRectifiable m (S ∩ W) := by
    rw [inter_comm]
    exact Surface.piece h.1.2.2.1
  obtain ⟨B,hB⟩ := VarifoldTheory.realization (θ := fun _ : W => 1) ow (Nat.le_succ m)
    inter_subset_right (h.1.2.1.inter ow.measurableSet.nullMeasurableSet) hr ht
    aemeasurable_const (Eventually.of_forall fun _ => one_pos) lf
  refine ⟨B,hB,?_,?_,?_⟩
  · intro X
    let Y : VariationTest U := ⟨X.val,X.property.1,X.property.2.1,X.property.2.2.trans hw⟩
    have hz := stationary_integral h hv Y
    rw [Varifold.firstVariation,hB.2,tangentGraphMeasure,
      integral_map hB.1.graph_aemeasurable (Rescaling.div_cont X).aestronglyMeasurable,
      unitWeight,surfaceMeasure,integral_subtype_comap ow.measurableSet
        (fun y => tangentialDiv (T y) X.val y),Measure.restrict_restrict ow.measurableSet,
      inter_eq_right.mpr inter_subset_right,inter_comm,← Measure.restrict_restrict ow.measurableSet]
    rw [← integral_indicator ow.measurableSet]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) hz
    by_cases hy : y ∈ W
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      simp [Y,tangentialDiv,fderiv_of_notMem_tsupport ℝ (mt (@X.property.2.2 y) hy)]
  · rw [ambient hB,ambient h,Measure.restrict_restrict ow.measurableSet,inter_comm]
  · have he := Rescaling.support_pull hj V.weight one_pos
    rw [ENNReal.ofReal_one,one_smul] at he
    rw [Varifold.relativeSupport,Varifold.M,hB.weight_eq,eq,he]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨inclusion hw z,hz,rfl⟩,z.property⟩
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      exact ⟨⟨z.val,hy⟩,hz,rfl⟩

lemma zeroCurvature (hv : V.Stationary) : V.HasBoundedMeanCurvature 0 := by
  let Z : LocalVectorMeasure U (E (m+1)) :=
    ⟨fun _ => 0, fun _ => by simp; infer_instance, fun _ _ _ => by simp⟩
  refine ⟨⟨integrable_zero _ _ _ |>.locallyIntegrable,Z,?_,?_⟩,?_⟩
  · intro X W _
    simp [hv X,Z,VectorMeasure.integral_zero_vectorMeasure]
  · intro W A _
    simp [Z]
  · simp [Varifold.curvatureBound]

lemma gapBound {P Q : G (m+1) m} {e v : E (m+1)} (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hp : ∀ z, P.val z = z - ⟪e,z⟫ • e) (hq : ∀ z, Q.val z = z - ⟪v,z⟫ • v) :
    projectionGapSq Q P ≤ ((m+1 : ℕ) : ℝ) * 8 * ‖v-e‖ := by
  rw [mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ (8 * ‖v-e‖) ?_).trans (by simp)
  intro i _
  let z := EuclideanSpace.basisFun (Fin (m+1)) ℝ i
  have hz : ‖z‖ = 1 := OrthonormalBasis.norm_eq_one _ _
  have h : ‖(Q.val - P.val) z‖ ≤ ‖v-e‖ + ‖v-e‖ := by
    rw [sub_apply,hq,hp,
      show z - ⟪v,z⟫ • v - (z - ⟪e,z⟫ • e) =
        -(⟪v-e,z⟫ • v + ⟪e,z⟫ • (v-e)) by rw [inner_sub_left,sub_smul,smul_sub]; abel,
      norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,hv,mul_one]
      simpa [hz] using (norm_inner_le_norm (𝕜 := ℝ) (v-e) z)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        simpa [he,hz] using (norm_inner_le_norm (𝕜 := ℝ) e z))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have hd := norm_sub_le v e
  rw [he,hv] at hd
  nlinarith [norm_nonneg (v-e)]

lemma smallBall (hp : IsOutwardPolar s μ ν) (hw : V.weight = μ)
    (ht : ∀ᵐ y ∂μ, ∀ z, (T y.val).val z = z - ⟪ν y,z⟫ • ν y)
    {x : E (m+1)} (hx : x ∈ reducedBoundary μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℝ) (P : G (m+1) m), 0 < r ∧ ball x r ⊆ U ∧
      V.ballMass x r ≤ (A056.ω m + ENNReal.ofReal ε) * ENNReal.ofReal r ^ m ∧
      (∫⁻ y in ball x r, ENNReal.ofReal (projectionGapSq (T y) P) ∂V.ambientWeight) /
        ENNReal.ofReal r ^ m ≤ ENNReal.ofReal ε := by
  have ho := V.property.1
  obtain ⟨hs,hs'⟩ := cutPolar ho hp
  have hd : hasDensity m V.ambientWeight x 1 := by
    rw [Varifold.ambientWeight,hw]
    exact (perimeterBlowup ho hs hs' x hx).2.2.2.1
  have hω := (ω_lt_top m).ne
  have hω' := (ω_pos m).ne'
  have hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), V.ballMass x r ≤
      (A056.ω m + ENNReal.ofReal ε) * ENNReal.ofReal r ^ m := by
    have lt : (1 : ℝ≥0∞) < (A056.ω m + ENNReal.ofReal ε) / A056.ω m := by
      rw [ENNReal.lt_div_iff_mul_lt (.inl hω') (.inl hω),one_mul]
      exact ENNReal.lt_add_right hω (ENNReal.ofReal_pos.mpr hε).ne'
    filter_upwards [hd.eventually (gt_mem_nhds lt), self_mem_nhdsWithin] with r h hr
    change densityRatio m V.ambientWeight x r < _ at h
    rw [V.densityRatio_massRatio x r hr,ENNReal.div_lt_iff (.inl hω') (.inl hω),
      ENNReal.div_mul_cancel hω' hω] at h
    exact (ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).mp h.le
  obtain ⟨e,hl,he⟩ := hx.2
  have hdim : Module.finrank ℝ (ℝ ∙ e)ᗮ = m := by
    have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (show e ≠ 0 by intro h; simp [h] at he),
      finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨P,hP⟩ := plane_exists _ hdim
  have hproj := projection (P := P) he (by
    rw [hP]; ext z; exact Submodule.mem_orthogonal_singleton_iff_inner_left)
  let C : ℝ := ((m+1 : ℕ) : ℝ) * 8
  have hc : 0 ≤ C := by unfold C; positivity
  have hl' := (PerimeterLimit.errorLimit hp he hl
    (Blowup.estimates ho hs hs' hx).1 one_pos).const_mul C
  simp only [one_mul,Nat.add_sub_cancel,mul_zero] at hl'
  obtain ⟨r,hr,hsub,hb,herr⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    ((Surface.small ho hx.1.choose).and (hm.and (hl'.eventually (gt_mem_nhds hε))))).exists
  change 0 < r at hr
  refine ⟨r,P,hr,hsub,hb,?_⟩
  let A : Set U := Subtype.val ⁻¹' ball x r
  have hfin : μ A < ⊤ := by
    rw [Varifold.ballMass,Varifold.ambientWeight,hw,
      Measure.map_apply measurable_subtype_coe measurableSet_ball] at hb
    exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨hω.lt_top,ENNReal.ofReal_lt_top⟩) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfin.ne
  have hi : Integrable ν (μ.restrict A) :=
    (integrable_const (1 : ℝ)).mono' hp.1.restrict.aestronglyMeasurable
      ((ae_restrict_of_ae hp.2.1).mono fun _ h => h.le)
  rw [Varifold.ambientWeight,hw,Measure.restrict_map measurable_subtype_coe measurableSet_ball,
    (MeasurableEmbedding.subtype_coe ho.measurableSet).lintegral_map,
    ENNReal.div_le_iff (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine le_trans (b := ∫⁻ y in A, ENNReal.ofReal (C * ‖ν y-e‖) ∂μ) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae hp.2.1] with y hy hu
    exact ENNReal.ofReal_le_ofReal (gapBound he hu hproj hy)
  · rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y => C * ‖ν y-e‖) ((hi.sub (integrable_const e)).norm.const_mul C)
        (Eventually.of_forall fun _ => mul_nonneg hc (norm_nonneg _)),
      integral_const_mul,← ENNReal.ofReal_pow hr.le,← ENNReal.ofReal_mul hε.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_le_iff₀ (by positivity : 0 < r ^ m),div_eq_mul_inv,mul_assoc,mul_comm _ (_⁻¹)]
    exact le_of_lt herr

lemma expandSurface {M : Set (E (m+1))} (h : V.Represents S (fun _ => 1) T)
    (hs : S ⊆ M) (hu : M ⊆ U) (he : V.ambientWeight = (H m).restrict M) :
    V.Represents M (fun _ => 1) T := by
  have hz : H m (M \ S) = 0 := by
    have hz := ae_iff.mp (ae_restrict_mem₀ h.1.2.1)
    rw [← ambient h,he] at hz
    exact measure_mono_null (show M \ S ⊆ {x | x ∉ S} ∩ M from fun _ hx => ⟨hx.2,hx.1⟩)
      (le_zero_iff.mp ((Measure.le_restrict_apply _ _).trans hz.le))
  have ha : S =ᵐ[H m] M := by
    apply ae_iff.mpr
    apply measure_mono_null _ hz
    intro x hx
    change ¬ (x ∈ S) = (x ∈ M) at hx
    simp only [eq_iff_iff] at hx
    exact ⟨by by_contra hn; exact hx ⟨fun hy => (hn (hs hy)).elim,fun hy => (hn hy).elim⟩,
      fun hy => hx ⟨fun _ => hs hy,fun _ => hy⟩⟩
  have enlarge (A : Set (E (m+1))) (ha : H m (S \ A) = 0) : H m (M \ A) = 0 := by
    apply measure_mono_null _ (measure_union_null hz ha)
    intro y hy
    by_cases hys : y ∈ S
    · exact Or.inr ⟨hys,hy.2⟩
    · exact Or.inl ⟨hy.1,hys⟩
  have hr : CountablyRectifiable m M := by
    obtain ⟨D,f,hf,hd⟩ := h.1.2.2.1
    exact ⟨D,f,hf,enlarge _ hd⟩
  have ht : HasChartTangents M T := by
    obtain ⟨D,hd,hD⟩ := h.1.2.2.2.1
    exact ⟨D,enlarge _ hd,fun i => ⟨(hD i).1.trans hs,(hD i).2⟩⟩
  refine ⟨⟨hu,h.1.2.1.congr ha,hr,ht,?_⟩,?_⟩
  · unfold surfaceWeight surfaceMeasure
    rw [← he,ambient h]
    exact h.1.2.2.2.2
  · unfold tangentGraphMeasure surfaceWeight surfaceMeasure
    rw [← he,ambient h]
    exact h.2

lemma graphStationary {D : Disk m} {u : E m → ℝ} {b n : E (m+1)}
    {ι : E m →ₗᵢ[ℝ] E (m+1)} (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫ = 0)
    (hu : ContDiffOn ℝ 1 u D.domain)
    (h : V.Represents (parametrization b ι n u '' D.domain) (fun _ => 1) T)
    (hv : V.Stationary) : StationaryUnit D u := by
  classical
  let g := parametrization b ι n u
  let p := base b ι
  have pg (x) : p (g x) = x := base_graph ho x
  have hp : Differentiable ℝ p :=
    (ContinuousLinearMap.adjoint ι.toContinuousLinearMap).differentiable.comp
      (differentiable_id.sub_const _)
  have dg (x) (hx : x ∈ D.domain) : DifferentiableAt ℝ g x :=
    ((graph_contDiff hu).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero
  have dim (x) (hx : x ∈ D.domain) : ∃ Q : G (m+1) m,
      planeSubspace Q = (fderiv ℝ g x).range := by
    have hi : Function.Injective (fderiv ℝ g x) := by
      have he := fderiv_comp x (hp (g x)) (dg x hx)
      rw [show p ∘ g = id from funext pg,fderiv_id] at he
      intro v w hvw
      exact calc
        v = (fderiv ℝ p (g x)) (fderiv ℝ g x v) := DFunLike.congr_fun he v
        _ = w := by rw [hvw]; exact (DFunLike.congr_fun he w).symm
    exact plane_exists _ ((LinearMap.finrank_range_of_inj hi).trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ)))
  let R := fun y => if hy : p y ∈ D.domain then (dim _ hy).choose else T y
  have hr (x) (hx : x ∈ D.domain) : planeSubspace (R (g x)) = (fderiv ℝ g x).range := by
    simp only [R,pg,dite_eq_left hx]
    exact (dim x hx).choose_spec
  have cone {A : Set (E (m+1))} (ha : A ⊆ g '' D.domain)
      {y} (hy : y ∈ A) (ht : HasApproxTangent A y (T y)) : HasApproxTangent A y (R y) := by
    obtain ⟨x,hx,rfl⟩ := ha hy
    refine ⟨ht.1,fun a ha' => ?_⟩
    let L := perpProj (R (g x))
    have hdg : HasFDerivAt g (fderiv ℝ g x) (p (g x)) := by
      rw [pg]; exact (dg x hx).hasFDerivAt
    have hd := L.hasFDerivAt.comp (g x) (hdg.comp (g x) (hp _).hasFDerivAt)
    have he (z) : L (fderiv ℝ g x z) = 0 := by
      have hz : fderiv ℝ g x z ∈ planeSubspace (R (g x)) := by rw [hr x hx]; exact ⟨z,rfl⟩
      simp only [L,perpProj,sub_apply,one_apply_eq_self,
        plane_projection,Submodule.starProjection_eq_self_iff.mpr hz,sub_self]
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hd.isLittleO.def (half_pos ha'))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr'
    have empty : (A ∩ ball (g x) r) \ (X (g x) (R (g x)) a ∪ {g x}) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨⟨hy,hyb⟩,hno⟩
      have hne : y ≠ g x := fun e => hno (Or.inr e)
      have hbd := hδ' (ball_subset_ball hr'.2.le hyb)
      obtain ⟨z,hz,rfl⟩ := ha hy
      apply hno
      left
      refine ⟨hne,?_⟩
      simp only [mem_ofPred_eq,Function.comp_apply,pg,ContinuousLinearMap.comp_apply,he,sub_zero] at hbd
      rw [map_sub]
      exact hbd.trans_lt (mul_lt_mul_of_pos_right (half_lt_self ha') (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    rw [empty,measure_empty,mul_zero]
  have hc : HasChartTangents (g '' D.domain) R := by
    obtain ⟨A,hA,hh⟩ := h.1.2.2.2.1
    refine ⟨A,hA,fun i => ⟨(hh i).1,(hh i).2.1,?_⟩⟩
    apply measure_mono_null _ (hh i).2.2
    intro y hy
    exact ⟨hy.1,fun ht => hy.2 (cone (hh i).1 hy.1 ht)⟩
  have eq := (VarifoldTheory.representation h).2.2.1 R hc
  obtain ⟨B,hB⟩ := VarifoldTheory.realization V.property.1 (Nat.le_succ m)
    h.1.1 h.1.2.1 h.1.2.2.1 hc h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2
  have : B = V := Subtype.ext (hB.2.trans eq.symm)
  subst B
  exact ⟨b,ι,n,hn,ho,U,V,R,hB,hr,hv⟩

lemma pullHolder {D B C : Disk m} {α : ℝ≥0} {u : E m → ℝ}
    (ha : α ≤ 1) (hu : D.LocalHolder 1 α u) (L : E m →L[ℝ] E m)
    (hc : closure C.domain ⊆ D.domain) (hb : MapsTo L B.domain C.domain) :
    B.LocalHolder 1 α (u ∘ L) := by
  obtain ⟨hd,hh⟩ := (lh_succ (n := 0)).mp hu
  have hmap : MapsTo L B.domain D.domain := hb.mono_right (subset_closure.trans hc)
  refine (lh_succ (n := 0)).mpr ⟨hd.comp L.differentiable.differentiableOn hmap,?_⟩
  have hf : B.LocalHolder 0 α ((fderiv ℝ u) ∘ L) := by
    refine lh_zero.mpr ⟨(lh_zero.mp hh).1.comp L.continuous.continuousOn hmap,?_⟩
    obtain ⟨K,hK⟩ := (lh_zero.mp hh).2 C hc
    have h := hK.comp (L.lipschitzWith.lipschitzOnWith.holderOnWith) hb
    rw [mul_one] at h
    exact fun A hA => ⟨_,h.mono (subset_closure.trans hA)⟩
  apply lh_congr (lh_comp ha hf (G := fun M => M.comp L)
    (contDiff_id.clm_comp contDiff_const))
  intro x hx
  exact ((hd.differentiableAt (isOpen_ball.mem_nhds (hmap hx))).hasFDerivAt.comp
    x L.hasFDerivAt).fderiv

lemma patch {b : E (m+1)} {δ : ℝ} (hδ : 0 < δ) (hsub : ball b δ ⊆ U)
    (h : V.Represents S (fun _ => 1) T) (hv : V.Stationary)
    (hm : V.ambientWeight.restrict (ball b δ) =
      (H m).restrict (V.relativeSupport ∩ ball b δ))
    {P : G (m+1) m} {n : E (m+1)} {ι : E m →ₗᵢ[ℝ] E (m+1)}
    (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫ = 0)
    (hp : P.val n = 0)
    (p : E (m+1) →L[ℝ] E m) (pi' : ∀ z, p (ι z) = z) (pn : p n = 0)
    (ip : ∀ v, ι (p v) = P.val v)
    {B : Disk m} {u : E m → ℝ} {α : ℝ≥0} (ha : 0 < α) (hu : B.LocalHolder 1 α u)
    (hb : 0 ∈ B.domain)
    (hg : ∀ z ∈ B.domain, parametrization b ι n u z ∈ ball b δ)
    (he : ∀ y ∈ ball b δ, p (y-b) ∈ B.domain →
      (y ∈ V.relativeSupport ↔ y = parametrization b ι n u (p (y-b))))
    (bs : S ⊆ V.relativeSupport) :
    ∃ (f : E (m+1) → E (m+1)) (r : ℝ), 0 < r ∧ ball b r ⊆ U ∧
      ContDiffOn ℝ ∞ f (ball b r) ∧
      ∀ y ∈ ball b r, y ∈ V.relativeSupport ↔
        perpProj P (y-b) = perpProj P (f (b + P.val (y-b))) := by
  let g := parametrization b ι n u
  let W := ball b δ ∩ (fun y => p (y-b)) ⁻¹' B.domain
  have ow : IsOpen W := isOpen_ball.inter (isOpen_ball.preimage (by fun_prop))
  have bw : b ∈ W := ⟨mem_ball_self hδ,by simpa using hb⟩
  have wg : V.relativeSupport ∩ W = g '' B.domain := by
    ext y
    constructor
    · rintro ⟨hy,hyb,hyp⟩
      exact ⟨_,hyp,((he y hyb hyp).mp hy).symm⟩
    · rintro ⟨z,hz,rfl⟩
      have e : p (g z - b) = z := by simp [g,parametrization,add_assoc,pi',pn]
      have hy : p (g z-b) ∈ B.domain := e.symm ▸ hz
      exact ⟨(he _ (hg z hz) hy).mpr (by rw [e]),hg z hz,hy⟩
  have wu : W ⊆ U := inter_subset_left.trans hsub
  obtain ⟨R,hR,hst,hw,_⟩ := localize h hv ow wu
  have hw' : R.ambientWeight = (H m).restrict (V.relativeSupport ∩ W) := by
    rw [hw,← Measure.restrict_restrict_of_subset (show W ⊆ ball b δ from inter_subset_left),
      hm,Measure.restrict_restrict ow.measurableSet,inter_comm W,inter_assoc,
      inter_eq_right.mpr (show W ⊆ ball b δ from inter_subset_left)]
  have hr := expandSurface hR (inter_subset_inter bs Subset.rfl) inter_subset_right hw'
  rw [wg] at hr
  have stat := graphStationary hn ho (by simpa using hu.1) hr hst
  have smooth := (smoothGraph B u α ha hu stat).2.2
  obtain ⟨r,hr,hrw⟩ := isOpen_iff.mp ow b bw
  refine ⟨fun y => u (p (y-b)) • n,r,hr,hrw.trans wu,
    (smooth.comp (by fun_prop : ContDiffOn ℝ ∞ (fun y => p (y-b)) (ball b r))
      (fun y hy => (hrw hy).2)).smul contDiffOn_const,?_⟩
  intro y hy
  dsimp only
  rw [he y (hrw hy).1 (hrw hy).2,add_sub_cancel_left,← ip,pi',parametrization,
    perpProj,sub_apply,sub_apply,
    one_apply_eq_self,one_apply_eq_self,map_smul,hp,smul_zero,sub_zero,
    ip,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  abel

lemma smoothChart (h : V.Represents S (fun _ => 1) T) (hv : V.Stationary)
    (bs : S ⊆ V.relativeSupport) (b : U) (hb : b ∈ V.weight.support)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hsub : ball b.val δ ⊆ U)
    (hm : V.ambientWeight.restrict (ball b.val δ) =
      (H m).restrict (V.relativeSupport ∩ ball b.val δ))
    {P : G (m+1) m} (D : Disk m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
    (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (m+1-m)) (u : E m → E (m+1-m))
    (hd : D.center = 0) (hu : u 0 = 0) {α : ℝ≥0} (ha : 0 < α) (ha' : α < 1)
    (hh : D.LocalHolder 1 α u)
    (hg : V.relativeSupport ∩ ball b.val δ =
      (fun y => r • ((I y).val + (J.symm (u y)).val) + b.val) '' D.domain ∩
        ball b.val δ) :
    IsSmoothSupportPoint m V.weight b := by
  obtain ⟨n,hn,hp,hperp⟩ := Sides.axis P rfl
  let ι := (planeSubspace P).subtypeₗᵢ.comp I.toLinearIsometry
  let p := I.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (planeSubspace P).orthogonalProjectionOnto
  have hno : n ∈ (planeSubspace P)ᗮ := by
    rw [plane_projection] at hp
    exact (Submodule.starProjection_apply_eq_zero_iff _).mp hp
  have ho (z) : ⟪ι z,n⟫ = 0 := Submodule.inner_right_of_mem_orthogonal (I z).property hno
  have pn : p n = 0 := by
    simp [p,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hno]
  have pi' (z) : p (ι z) = z := by
    change I.symm ((planeSubspace P).orthogonalProjectionOnto (I z).val) = z
    simp
  have ip (v) : ι (p v) = P.val v := by
    change (I (I.symm ((planeSubspace P).orthogonalProjectionOnto v))).val = _
    rw [I.apply_symm_apply,plane_projection]
    rfl
  let L : E m →L[ℝ] E m := r⁻¹ • ContinuousLinearMap.id ℝ _
  let A := fun w : E (m+1-m) => ⟪n,r • (J.symm w).val⟫
  let v := (A ∘ u) ∘ L
  let g := parametrization b.val ι n v
  let F := fun y => r • ((I y).val + (J.symm (u y)).val) + b.val
  have hA : ContDiff ℝ ∞ A := by
    unfold A
    apply ContDiff.inner ℝ contDiff_const
    change ContDiff ℝ ∞ (fun w => r • (planeSubspace P)ᗮ.subtypeL (J.symm w))
    fun_prop
  have hval := lh_comp ha'.le hh hA
  have fg (z) : g z = F (L z) := by
    have e : P.val (J.symm (u (L z))).val = 0 := by
      rw [plane_projection]
      exact (Submodule.starProjection_apply_eq_zero_iff _).mpr (J.symm _).property
    have eh : v z • n = r • (J.symm (u (L z))).val := by
      change ⟪n,r • (J.symm (u (L z))).val⟫ • n = _
      rw [← hperp,perpProj,sub_apply,one_apply_eq_self,map_smul,e,smul_zero,sub_zero]
    have ei : r • (I (L z)).val = ι z := by
      change r • ι (L z) = ι z
      rw [← map_smul]
      simp [L,hr.ne']
    rw [show g z = b.val + ι z + v z • n from rfl,eh]
    unfold F
    rw [smul_add,ei]
    abel
  have pg (z) : p (g z - b.val) = z := by simp [g,parametrization,add_assoc,pi',pn]
  have eq (y) (hy : y ∈ ball b.val δ) (hz : L (p (y-b.val)) ∈ D.domain) :
      y ∈ V.relativeSupport ↔ y = g (p (y-b.val)) := by
    constructor
    · intro hs
      obtain ⟨w,_,hw⟩ := (show y ∈ F '' D.domain ∩ ball b.val δ from hg ▸
        (show y ∈ V.relativeSupport ∩ ball b.val δ from ⟨hs,hy⟩)).1
      have ew : g (r • w) = y := by rw [fg]; simpa [L,hr.ne'] using hw
      rw [← ew,pg]
    · intro hy'
      have hmem : y ∈ V.relativeSupport ∩ ball b.val δ := by
        rw [hg]
        exact ⟨⟨_,hz,((fg _).symm.trans hy'.symm)⟩,hy⟩
      exact hmem.1
  let C : Disk m := ⟨D.dim_pos,0,D.radius / 2,half_pos D.radius_pos⟩
  have hc : closure C.domain ⊆ D.domain := by
    rw [Disk.domain,Disk.domain,hd]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self D.radius_pos))
  have h0 : L 0 ∈ C.domain := by rw [map_zero]; exact mem_ball_self C.radius_pos
  have cv : ContinuousAt v 0 :=
    (hval.1.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hc (subset_closure h0)))).comp L.continuous.continuousAt
  have cg : ContinuousAt g 0 :=
    (continuousAt_const.add ι.continuous.continuousAt).add (cv.smul continuousAt_const)
  have g0 : g 0 = b.val := by rw [fg]; simp [F,hu]
  obtain ⟨d,hd',hd''⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (L.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h0))
      (cg.preimage_mem_nhds (isOpen_ball.mem_nhds (show g 0 ∈ ball b.val δ by
        rw [g0]; exact mem_ball_self hδ))))
  let B : Disk m := ⟨D.dim_pos,0,d,hd'⟩
  have hB : MapsTo L B.domain C.domain := fun _ hz => (hd'' hz).1
  exact ⟨rfl,hb,P,patch hδ hsub h hv hm hn ho hp p pi' pn ip ha
    (pullHolder ha'.le hval L hc hB) (mem_ball_self hd')
    (fun _ hz => (hd'' hz).2) (fun y hy hz => eq y hy (hc (subset_closure (hB hz)))) bs⟩

lemma regular (allard : Varifold.AllardSpec.allard) (hm : 1 ≤ m)
    (hp : IsOutwardPolar s V.weight ν)
    (h : V.Represents (reducedBoundary V.weight ν) (fun _ => 1) T)
    (hv : V.Stationary)
    (ht : ∀ᵐ y ∂V.weight, ∀ z, (T y.val).val z = z - ⟪ν y,z⟫ • ν y)
    (x : U) (hx : x.val ∈ reducedBoundary V.weight ν) :
    IsSmoothSupportPoint m V.weight x := by
  obtain ⟨ε,γ,α,hε,hγ,hγ',ha,ha',Hreg⟩ := allard hm (Nat.lt_succ_self m)
  obtain ⟨r,P,hr,hu,hb,htilt⟩ := smallBall hp (V := V) rfl ht hx hε
  obtain ⟨B,hB,hst,hw,hs⟩ := localize h hv isOpen_ball hu
  have hx' : x ∈ V.weight.support := hx.1.choose_spec
  have hxs : x.val ∈ B.relativeSupport := by
    rw [hs]
    exact ⟨⟨x,hx',rfl⟩,mem_ball_self hr⟩
  have hb' : B.ballMass x.val r ≤ (A056.ω m + ENNReal.ofReal ε) * ENNReal.ofReal r ^ m := by
    rw [Varifold.ballMass,hw,Measure.restrict_apply_self]
    exact hb
  have ht' : B.tilt P x.val r ≤ ENNReal.ofReal ε := by
    have hem := MeasurableEmbedding.subtype_coe
      (measurableSet_ball (x := x.val) (ε := r))
    rw [hB.tilt_eq_tangent,show {y : ↥(ball x.val r) | y.val ∈ ball x.val r} = univ from
      eq_univ_of_forall fun y => y.property,Measure.restrict_univ]
    rw [← hw,Varifold.ambientWeight,hem.lintegral_map] at htilt
    exact htilt
  have hi : B.IsIntegral := ⟨_,_,_,hB,Eventually.of_forall fun _ => ⟨1,by simp⟩⟩
  obtain ⟨hunit,D,I,J,u,hD,_,hu0,hholder,hg⟩ :=
    Hreg x.val r hr P B 0 hi (zeroCurvature hst) hxs hb'
      (by simp [Varifold.curvatureBound]) ht'
  have hsmall : ball x.val (γ*r) ⊆ ball x.val r :=
    ball_subset_ball (mul_le_of_le_one_left hr.le hγ'.le)
  rw [hw,Measure.restrict_restrict_of_subset hsmall,hs,inter_assoc,
    inter_eq_right.mpr hsmall] at hunit
  rw [hs,inter_assoc,inter_eq_right.mpr hsmall] at hg
  have bs : reducedBoundary V.weight ν ⊆ V.relativeSupport :=
    fun y hy => ⟨⟨y,hy.1.choose⟩,hy.1.choose_spec,rfl⟩
  exact smoothChart h hv bs x hx' (mul_pos hγ hr) hr (hsmall.trans hu) hunit
    D I J u hD hu0 ha ha' hholder hg

end A056.PerimeterRegularity

namespace A056
open PerimeterRegularity
theorem perimeterRegularity_conditional (allard : Varifold.AllardSpec.allard) :
    perimeterRegularitySpec := by
  intro m hm U s hmin μ ν hp x hx
  obtain ⟨_,T,V,hV,hw,ht⟩ := PerimeterTransport.boundaryPresentation deGiorgi hmin.1
    (m := m) rfl hp
  subst μ
  have ht' := ht.mono fun y hy => hy.2.2.2
  have hb : V.IsUnitBoundary s := by
    refine ⟨rfl,ν,(fun y => T y.val),hp,?_,ht',?_⟩
    · have ha := hV.1.graph_aemeasurable
      rw [← hV.weight_eq] at ha
      exact ha.snd
    · rw [hV.2,tangentGraphMeasure,← hV.weight_eq]
  have hv := PerimeterStationarity.stationary hmin hb
  have hr := regular allard hm hp hV hv ht' x hx
  obtain ⟨W,g,N,ow,xw,wu,hg,hn,hp',ha,_,he,_,_⟩ :=
    smoothSupportSides hmin.1 hmin.2.1 hp x hr
  refine ⟨hr,W,g,ow,xw,wu,hg,hn,hp',ha,fun y hy =>
    ⟨(he y hy).1,(he y hy).2.2.1,fun h => ((he y hy).2.2.2 h).1⟩,?_⟩
  obtain ⟨B,hB,hst,_⟩ := localize hV hv ow wu
  have eq : reducedBoundary V.weight ν ∩ W = {y ∈ W | g y = 0} := by
    ext y
    constructor
    · rintro ⟨hy,hyw⟩
      exact ⟨hyw,(he y hyw).2.2.1.mp ⟨⟨y,hy.1.choose⟩,hy.1.choose_spec,rfl⟩⟩
    · rintro ⟨hyw,hy⟩
      exact ⟨((he y hyw).2.2.2 hy).1,hyw⟩
  rw [eq] at hB
  exact ⟨B,T,hB,hst⟩

end A056

theorem _root_.«A056».«perimeterRegularity» : _root_.«A056».«perimeterRegularitySpec» :=
  @_root_.«A056».«perimeterRegularity_conditional» (@_root_.«A056».«Varifold».«allard»)
