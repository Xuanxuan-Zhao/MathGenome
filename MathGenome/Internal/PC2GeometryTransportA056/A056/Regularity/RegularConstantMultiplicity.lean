import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RegularConstantMultiplicity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VarifoldRescaling
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_ALLARD
noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold
open Rescaling VarifoldTheory
namespace ConstantMultiplicity
variable {N m : ℕ} {U M W : Set (E N)} {V : Varifold U m}
  {θ : U → ℝ} {T : E N → G N m} {q : ℕ}

lemma cutCharts (h : HasChartTangents M T) (ho : IsOpen W) :
    HasChartTangents (M ∩ W) T := by
  obtain ⟨D,hd,hD⟩ := h
  refine ⟨fun i => D i ∩ W, measure_mono_null ?_ hd, fun i =>
    ⟨inter_subset_inter (hD i).1 Subset.rfl, (measure_mono inter_subset_left).trans_lt (hD i).2.1,
      measure_mono_null ?_ (hD i).2.2⟩⟩
  · intro x hx
    exact ⟨hx.1.1, fun hx' => hx.2 (by
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨j,hj,hx.1.2⟩)⟩
  · rintro x ⟨⟨hx,hw⟩,hn⟩
    refine ⟨hx,fun ht => hn ?_⟩
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hw
    have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), D i ∩ W ∩ ball x t = D i ∩ ball x t := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with t ht
      rw [inter_assoc,inter_eq_self_of_subset_right ((ball_subset_ball ht.le).trans hs)]
    refine ⟨?_, fun a ha => (ht.2 a ha).congr' ?_⟩
    · unfold setUpperDensity
      rw [limsup_congr (show setDensityRatio m (D i ∩ W) x =ᶠ[𝓝[>] 0]
        setDensityRatio m (D i) x from e.mono fun t et => by simp only [setDensityRatio,et])]
      exact ht.1
    · exact e.mono fun t et => by simp only [et]

abbrev liftBundle (i : W ⊆ U) (z : GrassmannBundle W m) : GrassmannBundle U m :=
  (inclusion i z.1,z.2)

lemma inclOpen (V : Varifold U m) (ho : IsOpen W) (i : W ⊆ U) :
    IsOpenEmbedding (inclusion i) :=
  IsOpenEmbedding.of_comp _ V.property.1.isOpenEmbedding_subtypeVal ho.isOpenEmbedding_subtypeVal

lemma unitWeight (h : V.Represents M θ T) (ho : IsOpen W) (i : W ⊆ U)
    (hq : 1 ≤ q) (hc : ∀ᵐ x ∂surfaceMeasure U m M, x.val ∈ W → θ x = (q : ℝ)) :
    surfaceWeight m (M ∩ W) (fun _ : W => 1) =
      ENNReal.ofReal (q : ℝ)⁻¹ • V.weight.comap (inclusion i) := by
  have hj := (inclOpen V ho i).measurableEmbedding
  have hs : MeasurableSet ((Subtype.val : U → E N) ⁻¹' W) := measurable_subtype_coe ho.measurableSet
  have he : V.weight.restrict (Subtype.val ⁻¹' W) =
      (q : ℝ≥0∞) • (surfaceMeasure U m M).restrict (Subtype.val ⁻¹' W) := by
    rw [h.weight_eq,surfaceWeight,restrict_withDensity hs,← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem hs] with x hx hw
    simp [hx hw]
  have hr : range (inclusion i) = Subtype.val ⁻¹' W := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x.val,hx⟩,rfl⟩⟩
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  apply hj.map_injective
  rw [Measure.map_smul _ hj.measurable.aemeasurable,hj.map_comap,hr,he,smul_smul,ENNReal.ofReal_inv_of_pos hp,
    ENNReal.ofReal_natCast,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_smul]
  simp only [surfaceWeight,ENNReal.ofReal_one,withDensity_const,one_smul]
  apply (MeasurableEmbedding.subtype_coe V.property.1.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hj.measurable,← Measure.restrict_map
    measurable_subtype_coe ho.measurableSet,surface_map h]
  change (surfaceMeasure W m (M ∩ W)).map Subtype.val = _
  rw [surfaceMeasure,map_comap_subtype_coe ho.measurableSet,
    Measure.restrict_restrict ho.measurableSet,Measure.restrict_restrict ho.measurableSet,
    inter_eq_right.mpr inter_subset_right,inter_comm W M]

lemma normalize (h : V.Represents M θ T) (ho : IsOpen W) (i : W ⊆ U)
    (hq : 1 ≤ q) (hc : ∀ᵐ x ∂surfaceMeasure U m M, x.val ∈ W → θ x = (q : ℝ))
    (hfin : V.ambientWeight W < ∞) :
    ∃ B : Varifold W m, B.IsIntegral ∧
      B.weight = ENNReal.ofReal (q : ℝ)⁻¹ • V.weight.comap (inclusion i) ∧
      B.val.map (liftBundle i) = ENNReal.ofReal (q : ℝ)⁻¹ •
        V.val.restrict {z | z.1.val ∈ W} := by
  have hj := inclOpen V ho i
  have hk : MeasurableEmbedding (liftBundle (m := m) i) :=
    (hj.prodMap IsOpenEmbedding.id).measurableEmbedding
  have he := unitWeight h ho i hq hc
  have hr : range (inclusion i) = Subtype.val ⁻¹' W := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x.val,hx⟩,rfl⟩⟩
  have hf : IsFiniteMeasure (surfaceWeight m (M ∩ W) (fun _ : W => 1)) := by
    constructor
    rw [he, Measure.smul_apply,smul_eq_mul,hj.measurableEmbedding.comap_apply,image_univ,hr,
      ← Measure.map_apply measurable_subtype_coe ho.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hrect : CountablyRectifiable m (M ∩ W) := by
    obtain ⟨D,f,hf,hd⟩ := h.1.2.2.1
    exact ⟨D,f,hf,measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) hd⟩
  obtain ⟨B,hB⟩ := realization ho V.property.2.1 inter_subset_right
    (h.1.2.1.inter ho.measurableSet.nullMeasurableSet) hrect (cutCharts h.1.2.2.2.1 ho)
    (θ := fun _ => 1) aemeasurable_const (Eventually.of_forall fun _ => one_pos) inferInstance
  refine ⟨B,⟨_,_,_,hB,Eventually.of_forall fun _ => ⟨1,by simp⟩⟩,hB.weight_eq.trans he,?_⟩
  let g := fun x : U => (x,T x.val)
  have hab : AEMeasurable g ((surfaceWeight m (M ∩ W) (fun _ : W => 1)).map (inclusion i)) := by
    rw [he,Measure.map_smul _ hj.continuous.measurable.aemeasurable,hj.measurableEmbedding.map_comap,h.weight_eq]
    exact h.1.graph_aemeasurable.restrict.smul_measure _
  rw [hB.2,tangentGraphMeasure,AEMeasurable.map_map_of_aemeasurable
    hk.measurable.aemeasurable hB.1.graph_aemeasurable]
  change (surfaceWeight m (M ∩ W) (fun _ : W => 1)).map (g ∘ inclusion i) = _
  rw [← AEMeasurable.map_map_of_aemeasurable hab hj.continuous.measurable.aemeasurable,
    he,Measure.map_smul _ hj.continuous.measurable.aemeasurable,hj.measurableEmbedding.map_comap,hr,h.weight_eq,Measure.map_smul _ (show AEMeasurable g _ from h.1.graph_aemeasurable.restrict),
    h.2,tangentGraphMeasure,Measure.restrict_map_of_aemeasurable (s := {z : GrassmannBundle U m | z.1.val ∈ W}) h.1.graph_aemeasurable
      ((measurable_subtype_coe.comp measurable_fst) ho.measurableSet)]
  rfl

lemma curvature {B : Varifold W m} {F : U → E N} {d : ℝ} (hd : 0 < d)
    (i : W ⊆ U) (hf : V.HasGeneralizedMeanCurvature F)
    (hw : B.weight = ENNReal.ofReal d • V.weight.comap (inclusion i))
    (hb : B.val.map (liftBundle i) = ENNReal.ofReal d • V.val.restrict {z | z.1.val ∈ W}) :
    B.HasGeneralizedMeanCurvature (F ∘ inclusion i) := by
  obtain ⟨hi,ν,hν,hh⟩ := hf
  have hj := inclOpen V B.property.1 i
  have hm := hj.measurableEmbedding
  let Q := LinearIsometryEquiv.refl ℝ (E N)
  have := B.property.1.locallyCompactSpace
  refine ⟨locallyIntegrable_iff.mpr ?_,scaledPull Q ν hj d,?_,?_⟩
  · intro K hK
    rw [IntegrableOn,hw,Measure.restrict_smul]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [← hm.integrable_map_iff,map_cut hm _ hK.measurableSet]
    exact hi.integrableOn_isCompact (hK.image hj.continuous)
  · intro X O hO
    let Y : VariationTest U := ⟨X.val,X.property.1,X.property.2.1,X.property.2.2.trans i⟩
    have hs : Subtype.val ⁻¹' tsupport Y.val ⊆ (liftOpen hj O).val := by
      intro x hx
      exact ⟨⟨x.val,X.property.2.2 hx⟩,hO hx,rfl⟩
    have hk : MeasurableEmbedding (liftBundle (m := m) i) :=
      (hj.prodMap IsOpenEmbedding.id).measurableEmbedding
    let φ := fun z : GrassmannBundle U m => tangentialDiv z.2 X.val z.1.val
    have hz : ∀ z ∉ {z : GrassmannBundle U m | z.1.val ∈ W}, φ z = 0 := by
      intro z h
      have ht : z.1.val ∉ tsupport X.val := fun ht => h (X.property.2.2 ht)
      simp [φ,tangentialDiv,fderiv_of_notMem_tsupport ℝ ht]
    have hv : B.firstVariation X = d * V.firstVariation Y := by
      change (∫ z, φ (liftBundle i z) ∂B.val) = _
      rw [← hk.integral_map,hb,integral_smul_measure,ENNReal.toReal_ofReal hd.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero hz,smul_eq_mul]
      rfl
    let f := fun x : U => X.val x.val
    have hi' : Integrable f (ν.val (liftOpen hj O)).variation := by
      have := ν.property.1 (liftOpen hj O)
      obtain ⟨C,hC⟩ := X.property.2.1.exists_bound_of_continuous X.property.1.continuous
      exact Integrable.of_bound (X.property.1.continuous.comp
        continuous_subtype_val).aestronglyMeasurable C (Eventually.of_forall fun x => hC _)
    rw [hv,hν Y _ hs]
    change _ = ∫ᵛ x, f (inclusion i x) ∂[innerSL ℝ; d • localPull Q ν hj O]
    rw [VectorMeasure.integral_smul_vectorMeasure,← hm.integral_map_vectorMeasure (f := f),
      rotation_int Q _ _ (pushed Q hj ν O) f hi',smul_eq_mul]
    rfl
  · intro O s hs
    change d • ν.val (liftOpen hj O) (inclusion i '' s) = _
    rw [hh _ _ (hm.measurableSet_image.mpr hs)]
    change d • (-(∫ x in (inclusion i '' s) ∩ (inclusion i '' O.val), F x ∂V.weight)) = _
    rw [← image_inter hj.injective,← map_cut hm _ (hs.inter O.property.1.measurableSet),
      hm.integral_map,smul_neg,hw,Measure.restrict_smul,integral_smul_measure,
      ENNReal.toReal_ofReal hd.le]
    rfl

lemma cutWeight {B : Varifold W m} {d : ℝ} (i : W ⊆ U)
    (hw : B.weight = ENNReal.ofReal d • V.weight.comap (inclusion i)) :
    B.ambientWeight = ENNReal.ofReal d • V.ambientWeight.restrict W := by
  have hj := (inclOpen V B.property.1 i).measurableEmbedding
  have hr : range (inclusion i) = Subtype.val ⁻¹' W := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x.val,hx⟩,rfl⟩⟩
  rw [ambientWeight,hw,Measure.map_smul _ measurable_subtype_coe.aemeasurable,ambientWeight,
    Measure.restrict_map measurable_subtype_coe B.property.1.measurableSet,
    ← hr,← hj.map_comap,Measure.map_map measurable_subtype_coe hj.measurable]
  rfl

lemma cutSupport {B : Varifold W m} {d : ℝ} (hd : 0 < d) (i : W ⊆ U)
    (hw : B.weight = ENNReal.ofReal d • V.weight.comap (inclusion i)) :
    B.relativeSupport = V.relativeSupport ∩ W := by
  rw [relativeSupport,Varifold.M,hw,support_pull (inclOpen V B.property.1 i) _ hd]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨inclusion i y,hy,rfl⟩,y.property⟩
  · rintro ⟨⟨y,hy,rfl⟩,hx⟩
    exact ⟨⟨y.val,hx⟩,hy,rfl⟩

lemma cutTilt {a : E N} {r d : ℝ} {B : Varifold (ball a r) m}
    (hr : 0 < r) (hd : 0 < d) (i : ball a r ⊆ U)
    (hb : B.val.map (liftBundle i) = ENNReal.ofReal d • V.val.restrict {z | z.1.val ∈ ball a r})
    (hf : V.ambientWeight (ball a r) < ∞) (P : G N m) :
    B.tilt P a r = ENNReal.ofReal (d * ((r ^ m)⁻¹ *
      ∫ z in {z : GrassmannBundle U m | z.1.val ∈ ball a r}, projectionGapSq z.2 P ∂V.val)) := by
  have hk : MeasurableEmbedding (liftBundle (m := m) i) :=
    ((inclOpen V B.property.1 i).prodMap IsOpenEmbedding.id).measurableEmbedding
  have hfin : IsFiniteMeasure B.val := by
    constructor
    rw [← preimage_univ (f := liftBundle (m := m) i),← Measure.map_apply_of_aemeasurable (μ := B.val) hk.measurable.aemeasurable
      MeasurableSet.univ,hb,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    rw [ambientWeight,weight,Measure.map_apply measurable_subtype_coe measurableSet_ball,
      Measure.map_apply measurable_fst (measurable_subtype_coe measurableSet_ball)] at hf
    exact hf
  have := plane_compact N m
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (tilt_cont P).continuousOn
  have hi : Integrable (fun z : GrassmannBundle (ball a r) m => projectionGapSq z.2 P) B.val :=
    Integrable.of_bound ((tilt_cont P).comp continuous_snd).aestronglyMeasurable C
      (Eventually.of_forall fun z => hC _ (mem_univ _))
  have he : (∫ z, projectionGapSq z.2 P ∂B.val) =
      d * ∫ z in {z : GrassmannBundle U m | z.1.val ∈ ball a r}, projectionGapSq z.2 P ∂V.val := by
    let f := fun z : GrassmannBundle U m => projectionGapSq z.2 P
    change (∫ z, f (liftBundle i z) ∂B.val) = _
    rw [← hk.integral_map,hb,integral_smul_measure,ENNReal.toReal_ofReal hd.le,smul_eq_mul]
  have hs : {z : GrassmannBundle (ball a r) m | z.1.val ∈ ball a r} = univ :=
    eq_univ_of_forall fun z => z.1.property
  rw [Varifold.tilt,hs,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _),he,
    mul_left_comm d (r ^ m)⁻¹,ENNReal.ofReal_mul (show 0 ≤ (r ^ m)⁻¹ by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow hr.le,div_eq_mul_inv,mul_comm]

lemma smallMass {a : E N} {r d ε : ℝ} {B : Varifold (ball a r) m}
    (hr : 0 < r) (hd : 0 < d) (he : 0 < ε)
    (hw : B.ambientWeight = ENNReal.ofReal d • V.ambientWeight.restrict (ball a r))
    (hf : V.ambientWeight (ball a r) < ∞)
    (hb : d * ((r ^ m)⁻¹ * V.ambientWeight.real (ball a r)) < (ω m).toReal + ε) :
    B.ballMass a r ≤ (ω m + ENNReal.ofReal ε) * ENNReal.ofReal r ^ m := by
  have hh : d * V.ambientWeight.real (ball a r) ≤ ((ω m).toReal + ε) * r ^ m := by
    rw [← div_le_iff₀ (pow_pos hr _),div_eq_inv_mul,mul_left_comm]
    exact hb.le
  have ht := ENNReal.ofReal_le_ofReal hh
  rw [ENNReal.ofReal_mul hd.le,measureReal_def,ENNReal.ofReal_toReal hf.ne,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add ENNReal.toReal_nonneg he.le,
    ENNReal.ofReal_toReal (ω_lt_top m).ne,ENNReal.ofReal_pow hr.le] at ht
  rw [ballMass,hw,Measure.smul_apply,Measure.restrict_apply_self]
  exact ht

lemma bound {B : Varifold W m} {F : U → E N} {d C : ℝ}
    (i : W ⊆ U) (hF : B.HasGeneralizedMeanCurvature (F ∘ inclusion i))
    (hw : B.weight = ENNReal.ofReal d • V.weight.comap (inclusion i))
    (hc : ∀ᵐ y ∂V.weight, y.val ∈ W → ‖F y‖ ≤ C) :
    B.curvatureBound (F ∘ inclusion i) ≤ ENNReal.ofReal C := by
  rw [curvatureBound,eLpNorm_exponent_top hF.1.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_bound
  rw [hw]
  apply Measure.ae_smul_measure
  have hj := (inclOpen V B.property.1 i).measurableEmbedding
  apply (hj.ae_map_iff (p := fun y => ‖F y‖ ≤ C)).mp
  rw [hj.map_comap]
  filter_upwards [ae_restrict_of_ae hc,ae_restrict_mem hj.measurableSet_range] with y hy he
  obtain ⟨x,rfl⟩ := he
  exact hy x.property

lemma denseOfFull (V : Varifold U m) (ho : IsOpen W) {O : Set (E N)}
    (h : ∀ᵐ x ∂V.weight, x.val ∈ W → x.val ∈ O) :
    V.relativeSupport ∩ W ⊆ closure (V.relativeSupport ∩ O) := by
  rintro _ ⟨⟨x,hx,rfl⟩,hw⟩
  rw [_root_.mem_closure_iff]
  intro s hs hxs
  have hp := (Measure.mem_support_iff_forall x).mp hx
    (Subtype.val ⁻¹' (s ∩ W)) (((hs.inter ho).preimage continuous_subtype_val).mem_nhds
      (show x.val ∈ s ∩ W from ⟨hxs,hw⟩))
  by_contra hn
  apply hp.ne'
  apply compl_mem_ae_iff.mp
  filter_upwards [h,V.weight.support_mem_ae] with y hy hy' hys
  exact hn ⟨y.val,hys.1,⟨y,hy',rfl⟩,hy hys.2⟩

def Chart (V : Varifold U m) (q : ℕ) (α : ℝ≥0) (S : Set (E N)) : Prop :=
  ∃ (a : E N) (R γ : ℝ), 0 < R ∧ 0 < γ ∧ γ < 1 ∧ S = ball a (γ * R) ∧
    V.ambientWeight.restrict S = (q : ℝ≥0∞) • (H m).restrict (V.relativeSupport ∩ S) ∧
    ∃ (P : G N m) (D : Disk m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
      (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)) (u : E m → E (N-m)),
      D.center = 0 ∧ γ < D.radius ∧ u 0 = 0 ∧ D.LocalHolder 1 α u ∧
      V.relativeSupport ∩ S =
        (fun y => R • ((I y).val + (J.symm (u y)).val) + a) '' D.domain ∩ S

lemma transfer {a : E N} {r γ : ℝ} {B : Varifold (ball a r) m}
    (hq : 1 ≤ q) (hr : 0 < r) (hg : γ < 1) (i : ball a r ⊆ U)
    (hw : B.weight = ENNReal.ofReal (q : ℝ)⁻¹ • V.weight.comap (inclusion i))
    (hb : B.ambientWeight.restrict (ball a (γ * r)) =
      (H m).restrict (B.relativeSupport ∩ ball a (γ * r))) :
    V.ambientWeight.restrict (ball a (γ * r)) =
      (q : ℝ≥0∞) • (H m).restrict (V.relativeSupport ∩ ball a (γ * r)) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have hs : ball a (γ * r) ⊆ ball a r := ball_subset_ball (mul_le_of_le_one_left hr.le hg.le)
  rw [cutWeight i hw,Measure.restrict_smul,Measure.restrict_restrict_of_subset hs,
    cutSupport (inv_pos.mpr hp) i hw,inter_assoc,inter_eq_self_of_subset_right hs] at hb
  rw [← hb,smul_smul,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_smul]

end ConstantMultiplicity
open ConstantMultiplicity

theorem regularConstantMultiplicity_conditional (allardHyp : AllardSpec.allard) :
    RegularConstantMultiplicitySpec.regular := by
  intro N m hm hn
  obtain ⟨ε,γ,α,he,hg,hg',ha,ha',hall⟩ := allardHyp hm hn
  refine ⟨α,ha,ha',?_⟩
  intro U V F hF hloc M θ T h _ W ho hu q hq hc
  let family := {S : Set (E N) | S ⊆ W ∧ Chart V q α S}
  let O := ⋃₀ family
  have hop : IsOpen O := by
    apply isOpen_sUnion
    rintro S ⟨_,a,r,g,_,_,_,rfl,_⟩
    exact isOpen_ball
  have hsub : O ⊆ W := sUnion_subset fun _ hs => hs.1
  have hθ : ∀ᵐ x ∂V.weight, x.val ∈ W → θ x = (q : ℝ) := by
    rw [h.weight_eq]
    exact (withDensity_absolutelyContinuous _ _).ae_le hc
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  let d := (q : ℝ)⁻¹
  have hd : 0 < d := inv_pos.mpr hp
  have hfull : ∀ᵐ x ∂V.weight, x.val ∈ W → x.val ∈ O := by
    filter_upwards [VarifoldTheory.tangent hm h,hθ,V.weight.support_mem_ae] with x ht htx hx hxw
    obtain ⟨hdens,_,htilt⟩ := ht
    rw [htx hxw] at hdens
    have hmass := (real_mass hdens hp).const_mul d
    rw [← mul_assoc,show d * (q : ℝ) = 1 from inv_mul_cancel₀ hp.ne',one_mul] at hmass
    have ht' := htilt.const_mul d
    rw [mul_zero] at ht'
    obtain ⟨C,t,ht,hC⟩ := hloc x
    have hcurv : Tendsto (fun r : ℝ => r * max C 0) (𝓝[>] 0) (𝓝 0) := by
      have tid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using tid.mul_const (max C 0)
    obtain ⟨s,hs,hsw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hxw)
    obtain ⟨r,hr,hrs,hrt,hmass',htilt',hcurv'⟩ :=
      (eventually_mem_nhdsWithin.and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)).and
        ((hmass.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))).and
        ((ht'.eventually (gt_mem_nhds he)).and (hcurv.eventually (gt_mem_nhds he))))))).exists
    change 0 < r at hr
    have hw : ball x.val r ⊆ W :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall hrs.le).trans hsw)
    have i := hw.trans hu
    have hf : V.ambientWeight (ball x.val r) < ∞ := by
      have : IsLocallyFiniteMeasure V.weight := h.weight_eq.symm ▸ h.1.2.2.2.2.2.2.2
      have hk := IsInducing.subtypeVal.isCompact_preimage' (f := (Subtype.val : U → E N))
        (isCompact_closedBall x.val s) (by rw [Subtype.range_coe]; exact hsw.trans hu)
      rw [ambientWeight,Measure.map_apply measurable_subtype_coe measurableSet_ball]
      exact (measure_mono (preimage_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hrs.le)))).trans_lt hk.measure_lt_top
    obtain ⟨B,hB,hbw,hbv⟩ := normalize h isOpen_ball i hq
      (hc.mono fun y hy hyb => hy (hw hyb)) hf
    have hbF := curvature hd i hF hbw hbv
    have hbC := bound i hbF hbw (C := C)
      (hC.mono fun y hy hyb => hy (ball_subset_ball hrt.le hyb))
    have hsmall : ENNReal.ofReal r * B.curvatureBound (F ∘ inclusion i) ≤ ENNReal.ofReal ε := by
      apply (mul_le_mul_right hbC _).trans
      rw [← ENNReal.ofReal_mul hr.le]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (le_max_left C 0) hr.le).trans hcurv'.le)
    have hbT : B.tilt (T x.val) x.val r ≤ ENNReal.ofReal ε := by
      rw [cutTilt hr hd i hbv hf]
      exact ENNReal.ofReal_le_ofReal htilt'.le
    have hbS : x.val ∈ B.relativeSupport := by
      rw [cutSupport hd i hbw]
      exact ⟨⟨x,hx,rfl⟩,mem_ball_self hr⟩
    obtain ⟨hunit,hgraph⟩ := hall x.val r hr (T x.val) B (F ∘ inclusion i)
      hB ⟨hbF,hbC.trans_lt ENNReal.ofReal_lt_top⟩ hbS
      (smallMass hr hd he (cutWeight i hbw) hf hmass') hsmall hbT
    have hinner : ball x.val (γ * r) ⊆ ball x.val r :=
      ball_subset_ball (mul_le_of_le_one_left hr.le hg'.le)
    rw [cutSupport hd i hbw,inter_assoc,inter_eq_self_of_subset_right hinner] at hgraph
    exact mem_sUnion.mpr ⟨ball x.val (γ * r),⟨hinner.trans hw,x.val,r,γ,hr,hg,hg',rfl,
      transfer hq hr hg' i hbw hunit,T x.val,hgraph⟩,mem_ball_self (mul_pos hg hr)⟩
  refine ⟨O,hop,hsub,?_,denseOfFull V ho hfull,?_⟩
  · rw [ambientWeight,Measure.map_apply measurable_subtype_coe
      (ho.measurableSet.diff hop.measurableSet)]
    exact compl_mem_ae_iff.mp (hfull.mono fun _ hy hmem => hmem.2 (hy hmem.1))
  · intro x hx
    obtain ⟨S,hS,hxS⟩ := mem_sUnion.mp hx.2
    have hs : S ⊆ O := subset_sUnion_of_mem hS
    obtain ⟨a,r,g,hr,hg,hg',rfl,hw,hgph⟩ := hS.2
    exact ⟨a,r,g,hr,hg,hg',hxS,hs,hw,hgph⟩

end A056.Varifold

theorem _root_.«A056».«Varifold».«regularConstantMultiplicity» : _root_.«A056».«Varifold».«RegularConstantMultiplicitySpec».«regular» :=
  @_root_.«A056».«Varifold».«regularConstantMultiplicity_conditional» (@_root_.«A056».«Varifold».«allard»)
