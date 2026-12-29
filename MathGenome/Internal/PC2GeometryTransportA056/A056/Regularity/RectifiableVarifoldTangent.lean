import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION

noncomputable section
open MeasureTheory Filter Metric Set Function
open scoped Topology ENNReal CompactlySupported MeasureTheory
namespace A056.VarifoldTheory
variable {N m : ℕ} {U M : Set (E N)} {V W : Varifold U m}
  {θ : U → ℝ} {T : E N → G N m}

lemma surface_map (h : V.Represents M θ T) :
    (surfaceMeasure U m M).map Subtype.val = (H m).restrict M := by
  rw [surfaceMeasure, map_comap_subtype_coe V.property.1.measurableSet,
    Measure.restrict_restrict V.property.1.measurableSet, inter_eq_right.mpr h.1.1]

lemma ambient_ac (h : V.Represents M θ T) :
    V.ambientWeight ≪ (H m).restrict M := by
  unfold Varifold.ambientWeight
  rw [h.weight_eq, ← surface_map h]
  exact (withDensity_absolutelyContinuous _ _).map measurable_subtype_coe

theorem eq_of_weight : RectifiableVarifoldTangentSpec.eq_of_weight := by
  rintro N m U V W ⟨M,θ,T,h⟩ ⟨L,w,R,k⟩ he
  have ha := ambient_ac h
  have hb : V.ambientWeight ≪ (H m).restrict L := by
    rw [show V.ambientWeight = W.ambientWeight by rw [Varifold.ambientWeight, he]; rfl]
    exact ambient_ac k
  have ht : T =ᵐ[V.ambientWeight] R := by
    filter_upwards [ha.ae_le (ae_restrict_mem₀ h.1.2.1),
      hb.ae_le (ae_restrict_mem₀ k.1.2.1),
      ha.ae_le (ae_restrict_of_ae (overlap h.1.2.2.1 k.1.2.2.1 h.1.2.2.2.1 k.1.2.2.2.1))]
      with x hx hy hz using hz ⟨hx,hy⟩
  apply Subtype.ext
  rw [h.2,k.2,tangentGraphMeasure,tangentGraphMeasure,← h.weight_eq,← k.weight_eq,← he]
  apply Measure.map_congr
  filter_upwards [ae_of_ae_map (μ := V.weight) measurable_subtype_coe.aemeasurable ht]
    with x hx using Prod.ext rfl hx

lemma ambient_data (h : V.Represents M θ T) :
    ∃ w : E N → ℝ, (∀ x : U, w x = θ x) ∧
      AEMeasurable w ((H m).restrict M) ∧ (∀ᵐ x ∂(H m).restrict M, 0 < w x) ∧
      V.ambientWeight = ((H m).restrict M).withDensity (fun x => ENNReal.ofReal (w x)) ∧
      AEMeasurable T V.ambientWeight := by
  classical
  let w : E N → ℝ := fun x => if hx : x ∈ U then θ ⟨x,hx⟩ else 0
  have hw (x : U) : w x = θ x := dite_eq_left x.property
  have emb := MeasurableEmbedding.subtype_coe V.property.1.measurableSet
  refine ⟨w,hw,?_,?_,?_,?_⟩
  · rw [← surface_map h, emb.aemeasurable_map_iff, show w ∘ Subtype.val = θ from funext hw]
    exact h.1.2.2.2.2.2.1
  · rw [← surface_map h, emb.ae_map_iff]
    simpa only [hw] using h.1.2.2.2.2.2.2.1
  · rw [Varifold.ambientWeight,h.weight_eq,← surface_map h,surfaceWeight]
    ext s hs
    rw [Measure.map_apply emb.measurable hs,withDensity_apply _ (emb.measurable hs),
      withDensity_apply _ hs,Measure.restrict_map emb.measurable hs,emb.lintegral_map]
    simp only [hw]
  · rw [Varifold.ambientWeight,emb.aemeasurable_map_iff,h.weight_eq]
    exact h.1.2.2.2.2.1.mono_ac (withDensity_absolutelyContinuous _ _)

open FlatProof

def Scalar (m : ℕ) (μ : Measure (E N)) (x : E N) (P : G N m) (c : ℝ) : Prop :=
  hasDensity m μ x (ENNReal.ofReal c) ∧
  tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
    (ENNReal.ofReal c • (H m).restrict (planeSubspace P : Set (E N)))

/-- Use the weighted flat blowup on a finite restriction. Chart compatibility identifies its plane with the given field. -/
lemma scalar_piece (hm : 1 ≤ m) (h : V.Represents M θ T)
    {w : E N → ℝ} (hw : AEMeasurable w ((H m).restrict M))
    (hp : ∀ᵐ x ∂(H m).restrict M, 0 < w x)
    (he : V.ambientWeight = ((H m).restrict M).withDensity (fun x => ENNReal.ofReal (w x)))
    {B : Set (E N)} (hb : MeasurableSet B) (hf : H m B < ∞)
    (hv : V.ambientWeight B < ∞) :
    ∀ᵐ x ∂V.ambientWeight.restrict B, Scalar m (V.ambientWeight.restrict B) x (T x) (w x) := by
  let S := B ∩ M
  have hs : NullMeasurableSet S (H m) := hb.nullMeasurableSet.inter h.1.2.1
  have hr : CountablyRectifiable m S := by
    obtain ⟨D,f,hf',hz⟩ := h.1.2.2.1
    exact ⟨D,f,hf',measure_mono_null (sdiff_subset_sdiff_left inter_subset_right) hz⟩
  have hS : H m S < ∞ := (measure_mono inter_subset_left).trans_lt hf
  have : IsFiniteMeasure ((H m).restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  have ac := Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set (H m)
    (show S ⊆ M from inter_subset_right))
  have hpos : ∀ᵐ x ∂(H m).restrict S, 0 < w x := ac.ae_le hp
  have eq : V.ambientWeight.restrict B =
      ((H m).restrict S).withDensity (fun x => ENNReal.ofReal (w x)) := by
    rw [he,restrict_withDensity hb,Measure.restrict_restrict hb]
  have hi : Integrable w ((H m).restrict S) := by
    refine ⟨(hw.mono_ac ac).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (hpos.mono fun _ hx => hx.le)).mpr ?_⟩
    rw [← Measure.restrict_apply_univ B,eq,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hv
    exact hv
  obtain ⟨R,_,ha,hb'⟩ := flatBlowup hm V.property.2.1 hs hr inferInstance
  have ht : HasChartTangents S R := by
    refine ⟨fun _ : ℕ => S,by simp [iUnion_const],fun _ => ⟨Subset.rfl,hS,?_⟩⟩
    have hz := (ae_restrict_iff'₀ hs).mp (ha.mono fun _ hx => hx.2.2.2.1)
    simpa only [ae_iff,not_imp] using hz
  have ho := overlap hr h.1.2.2.1 ht h.1.2.2.2.1
  have : IsFiniteMeasure (V.ambientWeight.restrict B) := isFiniteMeasure_restrict.mpr hv.ne
  apply (show V.ambientWeight.restrict B ≪ (H m).restrict S by
    rw [eq]; exact withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [hpos,ae_restrict_mem₀ hs,ae_restrict_of_ae ho,
    hb' w (hpos.mono fun _ hx => hx.le) hi.locallyIntegrable] with x hx hxs hxo hxw
  rw [← eq,hxo ⟨hxs,hxs.2⟩] at hxw
  exact ⟨(flatConsequences hm V.property.2.1 _ _ _ _ (ENNReal.ofReal_pos.mpr hx)
    ENNReal.ofReal_lt_top hxw).1,hxw⟩

variable {μ : Measure (E N)} {x : E N} {B : Set (E N)} {c : ℝ}

/-- Differentiate the restricted weight against the total weight, then divide the density ratio by the resulting fraction. -/
lemma full_density [IsFiniteMeasure μ] (hb : MeasurableSet B) :
    ∀ᵐ x ∂μ.restrict B, ∀ c : ℝ, hasDensity m (μ.restrict B) x (ENNReal.ofReal c) →
      0 < c → hasDensity m μ x (ENNReal.ofReal c) := by
  filter_upwards [ae_restrict_mem hb,ae_restrict_of_ae (ae_tendsto_ball_rnDeriv (μ.restrict B) μ),
    ae_restrict_of_ae (Measure.rnDeriv_restrict_self μ hb)] with x hx ht he
  rw [he,indicator_of_mem hx] at ht
  intro c hd hc
  have hd' := ENNReal.Tendsto.div hd (Or.inr one_ne_zero) ht (Or.inr ENNReal.ofReal_ne_top)
  rw [div_one] at hd'
  apply hd'.congr'
  filter_upwards [hd.eventually (lt_mem_nhds (ENNReal.ofReal_pos.mpr hc))] with r hr
  have hp : μ.restrict B (ball x r) ≠ 0 := by
    intro hz
    simp [densityRatio,hz] at hr
  rw [densityRatio,densityRatio,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv, ENNReal.mul_inv
    (Or.inl hp) (Or.inl (measure_ne_top _ _)),inv_inv]
  calc
    _ = μ.restrict B (ball x r) * (μ.restrict B (ball x r))⁻¹ *
      (μ (ball x r) * (ω m * ENNReal.ofReal r ^ m)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hp (measure_ne_top _ _),one_mul]


lemma real_mass (hd : hasDensity m μ x (ENNReal.ofReal c)) (hc : 0 < c) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * μ.real (ball x r)) (𝓝[>] 0)
      (𝓝 (c * (ω m).toReal)) := by
  have t := ((ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hd).mul_const (ω m).toReal
  rw [ENNReal.toReal_ofReal hc.le] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [comp_apply, densityRatio, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, measureReal_def]
  have ho := ENNReal.toReal_pos (ω_pos m).ne' (ω_lt_top m).ne
  field_simp

/-- Pair the projection with the piece indicator. Small oscillation at a point of B forces membership in B as well as closeness of planes. -/
def mark (B : Set (E N)) (T : E N → G N m) (y : E N) :=
  ((T y).val, B.indicator (fun _ => (1 : ℝ)) y)

lemma mark_int [IsFiniteMeasure μ] (hb : MeasurableSet B) (ht : AEMeasurable T μ) :
    Integrable (mark B T) μ := by
  have := plane_compact N m
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show ContinuousOn (fun P : G N m => P.val) univ from continuous_subtype_val.continuousOn)
  have ha : AEMeasurable (mark B T) μ :=
    (measurable_subtype_coe.comp_aemeasurable ht).prodMk
      (measurable_const.indicator hb).aemeasurable
  apply Integrable.of_bound ha.aestronglyMeasurable (max C 1)
  filter_upwards with y
  rw [mark,Prod.norm_def]
  exact max_le_max (hC _ (mem_univ _)) (by by_cases hy : y ∈ B <;> simp [hy])

lemma scale_radius {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const R
  filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hR

def Osc (μ : Measure (E N)) (x : E N) (B : Set (E N)) (T : E N → G N m) :=
  Tendsto (fun r => ⨍ y in ball x r, ‖mark B T y - mark B T x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Bound the error by ε plus a multiple of the oscillation. The scaled ball mass has a finite limit, and the mean oscillation vanishes. -/
lemma error_limit [IsFiniteMeasure μ] (hd : hasDensity m μ x (ENNReal.ofReal c))
    (hc : 0 < c) (hi : Integrable (mark B T) μ) (hl : Osc μ x B T)
    {R : ℝ} (hR : 0 < R) (g : ℝ → E N → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ r y, ‖g r y‖ ≤ C)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ r y, ‖mark B T y - mark B T x‖ < δ → ‖g r y‖ ≤ ε) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y in ball x (r*R), g r y ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let D := fun y => ‖mark B T y - mark B T x‖
  have hD : Integrable D μ := (hi.sub (integrable_const _)).norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := R ^ m * (c * (ω m).toReal)
  obtain ⟨e,he,ha⟩ : ∃ e : ℝ, 0 < e ∧ A * e < ε := by
    have ht : Tendsto (fun e : ℝ => A * e) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).const_mul A
    obtain ⟨e,he,ha⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hε))).exists
    exact ⟨e,he,ha⟩
  obtain ⟨δ,hδ,hg⟩ := hu e he
  let L := C / δ
  have ht := (((real_mass hd hc).comp (scale_radius hR)).const_mul (R^m)).mul
    (((hl.comp (scale_radius hR)).const_mul L).const_add e)
  rw [mul_zero,add_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds ha)] with r hr hx
  change 0 < r at hr
  let s := ball x (r*R)
  have hbound : ‖∫ y in s, g r y ∂μ‖ ≤ ∫ y in s, e + L * D y ∂μ := by
    apply norm_integral_le_of_norm_le ((integrable_const e).add (hD.integrableOn.const_mul L))
    filter_upwards with y
    change ‖g r y‖ ≤ e + L * D y
    by_cases hy : D y < δ
    · exact (hg r y hy).trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg hC hδ.le) (norm_nonneg _)))
    apply (hb r y).trans
    exact le_add_of_nonneg_of_le he.le (by
      simpa [L,hδ.ne'] using mul_le_mul_of_nonneg_left (le_of_not_gt hy) (div_nonneg hC hδ.le))
  rw [integral_add (integrable_const _) (hD.integrableOn.const_mul _),
    integral_const, integral_const_mul,Measure.real,Measure.restrict_apply_univ,
    smul_eq_mul] at hbound
  rw [dist_zero_right,norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ m)⁻¹)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound (by positivity)) _
  apply lt_of_eq_of_lt _ hx
  change _ = R^m * (((r*R)^m)⁻¹ * μ.real s) * (e + L * ⨍ y in s, D y ∂μ)
  rw [mul_assoc, mul_assoc _ (μ.real s), mul_add (μ.real s),mul_left_comm (μ.real s) L,
    ← smul_eq_mul (μ.real s) (⨍ y in s, D y ∂μ), measure_smul_setAverage _ (measure_ne_top _ _)]
  simp only [measureReal_def,mul_pow]
  field_simp

def tilt (P S : G N m) : ℝ :=
  ∑ i : Fin N, ‖(S.val - P.val) (EuclideanSpace.basisFun (Fin N) ℝ i)‖ ^ 2

lemma tilt_cont (P : G N m) : Continuous (tilt P) := by
  unfold tilt
  fun_prop

lemma local_tilt [IsFiniteMeasure μ] (hd : hasDensity m μ x (ENNReal.ofReal c))
    (hc : 0 < c) (hi : Integrable (mark B T) μ) (hl : Osc μ x B T) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y in ball x r, tilt (T x) (T y) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have := plane_compact N m
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (tilt_cont (T x)).continuousOn
  have hc' := (norm_nonneg _).trans (hC (T x) (mem_univ _))
  have ht := error_limit hd hc hi hl one_pos (fun _ y => tilt (T x) (T y))
    hc' (fun _ y => hC _ (mem_univ _))
  simp only [mul_one] at ht
  apply ht
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (tilt_cont (T x) |>.continuousAt (x := T x)) ε hε
  refine ⟨δ,hδ,fun r y hy => ?_⟩
  have hh : dist (T y) (T x) < δ := by
    rw [plane_dist]
    exact lt_of_le_of_lt (le_max_left _ _) hy
  have hz : tilt (T x) (T x) = 0 := by simp [tilt]
  simpa only [hz,dist_zero_right] using (h hh).le


lemma test_radius (φ : C_c(E N × G N m, ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → ∀ y ∉ ball x (r * R), ∀ P : G N m, φ (η x r y,P) = 0 := by
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp
    (φ.hasCompactSupport.isCompact.image continuous_fst).isBounded
  let R := max A 0 + 1
  refine ⟨R,by unfold R; positivity,fun r hr y hy P => ?_⟩
  by_contra he
  have hh : ‖η x r y‖ < R := lt_add_of_le_of_pos
    ((hA _ ⟨(η x r y,P),subset_closure (show (η x r y,P) ∈ support φ from he),rfl⟩).trans
      (le_max_left _ _)) zero_lt_one
  rw [η,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hr] at hh
  exact hy (mem_ball.mpr (by rwa [dist_eq_norm]))

def GraphLimit (μ : Measure (E N)) (x : E N) (T : E N → G N m) (c : ℝ) :=
  ∀ φ : C_c(E N × G N m, ℝ),
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y, φ (η x r y,T y) ∂μ)
      (𝓝[>] 0) (𝓝 (c * ∫ y, φ (y,T x) ∂(H m).restrict (planeSubspace (T x) : Set (E N))))

lemma local_graph [IsFiniteMeasure μ] (hd : hasDensity m μ x (ENNReal.ofReal c))
    (hc : 0 < c) (hi : Integrable (mark B T) μ) (hl : Osc μ x B T)
    (hb : MeasurableSet B) (hx : x ∈ B) (ht : AEMeasurable T μ)
    (hs : Scalar m (μ.restrict B) x (T x) c) : GraphLimit μ x T c := by
  intro φ
  let f := fun y : E N => φ (y,T x)
  have hf : Continuous f := φ.continuous.comp (continuous_id.prodMk continuous_const)
  have hfs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image continuous_fst)
    exact fun y hy => ⟨(y,T x),subset_closure (show (y,T x) ∈ support φ from hy),rfl⟩
  have hlim := hs.2 f hf hfs
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le,smul_eq_mul] at hlim
  obtain ⟨R,hR,hz⟩ := test_radius (x := x) φ
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hc' := (norm_nonneg _).trans (hC (x,T x))
  let a := fun r y => φ (η x r y,T y)
  let b := fun r => B.indicator (fun y => f (η x r y))
  have ha (r y) : ‖a r y‖ ≤ C := hC _
  have hb' (r y) : ‖b r y‖ ≤ C := by
    unfold b
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]; exact hC _
    rw [indicator_of_notMem hy,norm_zero]; exact hc'
  have err := error_limit hd hc hi hl hR (fun r y => a r y - b r y)
    (add_nonneg hc' hc') (fun r y => (norm_sub_le _ _).trans (add_le_add (ha r y) (hb' r y)))
  have he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r y,
      ‖mark B T y - mark B T x‖ < δ → ‖a r y - b r y‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous) ε hε
    refine ⟨min δ 1,lt_min hδ one_pos,fun r y hy => ?_⟩
    have hym : y ∈ B := by
      by_contra hn
      have h' := (lt_min_iff.mp hy).2
      simp [mark,Prod.norm_def,hn,hx] at h'
    unfold b
    rw [indicator_of_mem hym]
    have hdist : dist (η x r y,T y) (η x r y,T x) < δ := by
      rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,plane_dist]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_min_iff.mp hy).1
    rw [← dist_eq_norm]
    exact (hu hdist).le
  have t := (err he).add hlim
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hη : Continuous (η x r) := by unfold η; fun_prop
  have ia : Integrable (a r) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable
      (hη.aemeasurable.prodMk ht)).aestronglyMeasurable C (Eventually.of_forall (ha r))
  have ib : Integrable (b r) μ := Integrable.of_bound
    ((hf.comp hη).measurable.indicator hb).aestronglyMeasurable C (Eventually.of_forall (hb' r))
  have hz' : ∀ y ∉ ball x (r*R), a r y - b r y = 0 := by
    intro y hy
    by_cases hym : y ∈ B <;> simp [a,b,f,hym,hz r hr y hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz',integral_sub ia ib,
    test_eq _ x m hf hr]
  unfold b
  rw [integral_indicator hb,← mul_add,sub_add_cancel]

def Limits (μ : Measure (E N)) (x : E N) (T : E N → G N m) (c : ℝ) :=
  hasDensity m μ x (ENNReal.ofReal c) ∧ GraphLimit μ x T c ∧
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y in ball x r, tilt (T x) (T y) ∂μ)
      (𝓝[>] 0) (𝓝 0)

lemma lift_limits {K : Set (E N)} (hk : K ∈ 𝓝 x) (h : Limits (μ.restrict K) x T c) :
    Limits μ x T c := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hk
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ball x r ⊆ K := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
    exact (ball_subset_ball (le_of_lt hr)).trans hsub
  refine ⟨h.1.congr' ?_,fun φ => (h.2.1 φ).congr' ?_,h.2.2.congr' ?_⟩
  · filter_upwards [ev] with r hr
    rw [densityRatio,densityRatio,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hr]
  · obtain ⟨R,hR,hz⟩ := test_radius (x := x) φ
    filter_upwards [self_mem_nhdsWithin, (scale_radius hR).eventually ev] with r hr hs
    have z : ∀ y ∉ ball x (r*R), φ (η x r y,T y) = 0 := fun y hy => hz r hr y hy _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z,
      Measure.restrict_restrict_of_subset hs,setIntegral_eq_integral_of_forall_compl_eq_zero z]
  · filter_upwards [ev] with r hr
    rw [Measure.restrict_restrict_of_subset hr]

lemma limits_piece (hm : 1 ≤ m) (h : V.Represents M θ T)
    {w : E N → ℝ} (hw : AEMeasurable w ((H m).restrict M))
    (hp : ∀ᵐ x ∂(H m).restrict M, 0 < w x)
    (he : V.ambientWeight = ((H m).restrict M).withDensity (fun x => ENNReal.ofReal (w x)))
    (ht : AEMeasurable T V.ambientWeight)
    {K : Set (E N)} (hk : IsOpen K) (hv : V.ambientWeight K < ∞)
    (hb : MeasurableSet B) (hf : H m B < ∞) :
    ∀ᵐ x ∂V.ambientWeight, x ∈ B ∩ K → Limits V.ambientWeight x T (w x) := by
  let μ := V.ambientWeight.restrict K
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hv.ne
  have hT : AEMeasurable T μ := ht.restrict
  have hi := mark_int hb hT
  have hs := scalar_piece hm h hw hp he (hb.inter hk.measurableSet)
    ((measure_mono inter_subset_left).trans_lt hf)
    ((measure_mono inter_subset_right).trans_lt hv)
  apply (ae_restrict_iff' (hb.inter hk.measurableSet)).mp
  rw [← Measure.restrict_restrict hb] at hs ⊢
  have hp' : ∀ᵐ x ∂V.ambientWeight, 0 < w x := (ambient_ac h).ae_le hp
  filter_upwards [hs,ae_restrict_mem hb,ae_restrict_of_ae (ae_restrict_mem hk.measurableSet),
    ae_restrict_of_ae (ae_restrict_of_ae hp'),full_density (m := m) (μ := μ) hb,
    ae_restrict_of_ae (ae_tendsto_ball_average_norm_sub hi.locallyIntegrable)]
    with x hsx hx hxk hc hh hl
  have hd := hh _ hsx.1 hc
  exact lift_limits (hk.mem_nhds hxk)
    ⟨hd,local_graph hd hc hi hl hb hx hT hsx,local_tilt hd hc hi hl⟩

/-- Intersect finite Hausdorff covers with relatively compact open patches to avoid requiring global finiteness of the weight. -/
lemma ambient_limits (hm : 1 ≤ m) (h : V.Represents M θ T) :
    ∀ᵐ x ∂V.weight, Limits V.ambientWeight x.val T (θ x) := by
  obtain ⟨w,hwx,hw,hp,he,ht⟩ := ambient_data h
  obtain ⟨D,hD,hf⟩ := h.1.2.2.2.1
  let B := fun i => toMeasurable (H m) (D i)
  have hb (i) : MeasurableSet (B i) := measurableSet_toMeasurable _ _
  have hfin (i) : H m (B i) < ∞ := by
    unfold B
    rw [measure_toMeasurable]
    exact (hf i).2.1
  have cov : ∀ᵐ x ∂V.ambientWeight, x ∈ ⋃ i, B i := by
    apply (ambient_ac h).ae_le
    apply (ae_restrict_iff'₀ h.1.2.1).mpr
    simp only [ae_iff,not_imp]
    exact measure_mono_null (sdiff_subset_sdiff_right (iUnion_mono
      (fun i => subset_toMeasurable (H m) (D i)))) hD
  have hu := V.property.1
  have := hu.locallyCompactSpace
  have : IsLocallyFiniteMeasure V.weight := h.weight_eq.symm ▸ h.1.2.2.2.2.2.2.2
  let L := CompactExhaustion.choice U
  let K := fun j => (Subtype.val : U → E N) '' interior (L j)
  have hk (j) : IsOpen (K j) := hu.isOpenMap_subtype_val _ isOpen_interior
  have hv (j) : V.ambientWeight (K j) < ∞ := by
    rw [Varifold.ambientWeight,Measure.map_apply measurable_subtype_coe (hk j).measurableSet]
    unfold K
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    exact (measure_mono interior_subset).trans_lt (L.isCompact j).measure_lt_top
  have hall : ∀ᵐ x ∂V.ambientWeight, ∀ i j, x ∈ B i ∩ K j →
      Limits V.ambientWeight x T (w x) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      limits_piece hm h hw hp he ht (hk j) (hv j) (hb i) (hfin i)
  filter_upwards [ae_of_ae_map (μ := V.weight) measurable_subtype_coe.aemeasurable cov,
    ae_of_ae_map (μ := V.weight) measurable_subtype_coe.aemeasurable hall] with x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := L.exists_mem x
  rw [← hwx x]
  exact hy i (j+1) ⟨hi,x,L.subset_interior_succ j hj,rfl⟩

lemma graph_integral (h : V.Represents M θ T) (f : E N → G N m → ℝ)
    (hf : Measurable (fun z : E N × G N m => f z.1 z.2)) :
    (∫ z, f z.1.val z.2 ∂V.val) = ∫ y, f y (T y) ∂V.ambientWeight := by
  have emb := MeasurableEmbedding.subtype_coe V.property.1.measurableSet
  rw [Varifold.ambientWeight,emb.integral_map,h.weight_eq,h.2,tangentGraphMeasure,
    integral_map h.1.graph_aemeasurable]
  exact (hf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
    measurable_snd)).aestronglyMeasurable

lemma rescale_integral (h : V.Represents M θ T) (φ : C_c(E N × G N m, ℝ))
    (x : E N) (r : ℝ) (hr : 0 < r) :
    (∫ z, φ (z.1.val,z.2) ∂V.rescale x r hr) =
      (r^m)⁻¹ * ∫ y, φ (η x r y,T y) ∂V.ambientWeight := by
  have hj : (fun z : GrassmannBundle U m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ (V.rescaleDiffeo x r hr).val.1 z.1) z.2)) =
      fun _ => (ENNReal.ofReal r ^ m)⁻¹ := by
    funext z
    change ENNReal.ofReal (planeJacobian (fderiv ℝ (η x r) z.1) z.2) = _
    rw [Varifold.planeJacobian_eta _ _ _ _ hr, ENNReal.ofReal_pow (inv_nonneg.mpr hr.le),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.inv_pow]
  have hη : Continuous (η x r) := by unfold η; fun_prop
  rw [Varifold.rescale,Varifold.push,hj,withDensity_const,integral_map (f := fun z : GrassmannBundle (η x r '' U) m => φ (z.1.val,z.2))
    (V.measurable_rescale_bundleMap x r hr).aemeasurable
    (φ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).aestronglyMeasurable,integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,smul_eq_mul,
    ← graph_integral h (fun y S => φ (η x r y,S))
      (φ.continuous.comp ((hη.comp continuous_fst).prodMk continuous_snd)).measurable]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change φ (η x r z.1,planeImage (fderiv ℝ (η x r) z.1) z.2) = _
  rw [Varifold.planeImage_eta _ _ _ _ hr]

lemma tilt_integral (h : V.Represents M θ T) (x : E N) (r : ℝ) :
    (∫ z in {z : GrassmannBundle U m | z.1.val ∈ ball x r}, tilt (T x) z.2 ∂V.val) =
      ∫ y in ball x r, tilt (T x) (T y) ∂V.ambientWeight := by
  let f := fun (y : E N) (S : G N m) => (ball x r).indicator (fun _ => tilt (T x) S) y
  have hf : Measurable (fun z : E N × G N m => f z.1 z.2) := by
    have eq : (fun z : E N × G N m => f z.1 z.2) =
        (Prod.fst ⁻¹' ball x r).indicator (fun z => tilt (T x) z.2) := by
      funext z
      by_cases hz : z.1 ∈ ball x r <;> simp [f,hz]
    rw [eq]
    exact ((tilt_cont _).measurable.comp measurable_snd).indicator
      (measurable_fst measurableSet_ball)
  have hs : MeasurableSet {z : GrassmannBundle U m | z.1.val ∈ ball x r} :=
    (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
  rw [← integral_indicator hs,← integral_indicator measurableSet_ball]
  refine Eq.trans ?_ ((graph_integral h f hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z.1.val ∈ ball x r <;> simp only [f,indicator,mem_setOf_eq,hz,if_true,if_false,not_false_eq_true]
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ ball x r <;> simp [f,hy]

theorem tangent : RectifiableVarifoldTangentSpec.tangent := by
  intro N m U V M θ T hm h
  filter_upwards [ambient_limits hm h] with x hx
  refine ⟨hx.1,fun φ => (hx.2.1 φ).congr' ?_,hx.2.2.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [dite_eq_left (show 0 < r from hr),rescale_integral h]
  · filter_upwards with r
    rw [← tilt_integral h]
    rfl

end A056.VarifoldTheory
