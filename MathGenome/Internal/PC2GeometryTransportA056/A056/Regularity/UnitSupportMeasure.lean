import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.UnitSupportMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace A056.Varifold
variable {N m : ℕ} {U : Set (E N)} {V : Varifold U m}

private lemma uniformLower (hm : 1 ≤ m) (hi : V.IsIntegral)
    {F : U → E N} (hf : V.HasBoundedMeanCurvature F) :
    ∃ L : ℝ≥0∞, 0 < L ∧ L ≠ ∞ ∧ ∀ x ∈ V.relativeSupport, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ball x r ⊆ U → L * ENNReal.ofReal r ^ m ≤ V.ballMass x r := by
  obtain ⟨⟨hl,ν,hν,he⟩,ht⟩ := hf
  let lam : LocalVectorMeasure U (E N) := ⟨fun W => -ν.val W, by
    constructor
    · intro W
      rw [VectorMeasure.variation_neg]
      exact ν.property.1 W
    · intro W D h
      rw [VectorMeasure.restrict_neg, ν.property.2 W D h]⟩
  have hn : V.HasNegativeFirstVariation lam := by
    intro X W hs
    rw [hν X W hs]
    simp only [lam, VectorMeasure.integral_neg_vectorMeasure, neg_neg]
  let B := (V.curvatureBound F).toReal
  have hb : ∀ᵐ z ∂V.weight, ‖F z‖ ≤ B := by
    filter_upwards [enorm_ae_le_eLpNormEssSup F V.weight] with z hz
    rw [← eLpNorm_exponent_top hl.aestronglyMeasurable] at hz
    simpa [B, curvatureBound] using ENNReal.toReal_mono ht.ne hz
  have ho : 0 < ω m := measure_ball_pos volume (0 : E m) one_pos
  refine ⟨ENNReal.ofReal (Real.exp (-B)) * ω m, pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ho.ne'), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (show ω m ≠ ∞ from measure_ball_lt_top.ne), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ r hr hr1 hu
  refine le_trans ?_ (ballMass_lower_of_integral V hm hi x hx r B hr hu lam hn F ?_
    hl.aestronglyMeasurable.restrict (ae_restrict_of_ae hb))
  · exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right
        ENNReal.toReal_nonneg hr1)))) _) _
  · intro W s hs _ hw
    simp only [lam, neg_apply, he W s hs, inter_eq_left.mpr hw, neg_neg]

private lemma fiveDiam (x : E N) (r : ℝ) :
    ediam (ball x (5*r)) ≤ ENNReal.ofReal (10*r) := by
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  linarith [dist_triangle_right y z x, mem_ball.mp hy, mem_ball.mp hz]

open Encodable

private lemma smallOpen (V : Varifold U m) (A : Set (E N)) (ha : A ⊆ V.relativeSupport)
    (hz : V.ambientWeight A = 0) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ O, A ⊆ O ∧ IsOpen O ∧ O ⊆ U ∧ V.ambientWeight O < ε := by
  have emb := MeasurableEmbedding.subtype_coe V.property.1.measurableSet
  have := (GrassmannPush.weight_radon V).2.2.1
  rw [ambientWeight, emb.map_apply] at hz
  obtain ⟨D,hd,hop,hlt⟩ := Set.exists_isOpen_lt_of_lt _ ε (hz.trans_lt hε)
  refine ⟨Subtype.val '' D, ?_, V.property.1.isOpenMap_subtype_val D hop,
    image_subset_iff.mpr (fun x _ => x.property), ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := ha hx
    exact ⟨y,hd hx,rfl⟩
  · rwa [ambientWeight, emb.map_apply, preimage_image_eq _ Subtype.val_injective]

theorem hausdorff_null_of_support : UnitSupportSpec.supportNull := by
  intro N m U V hm hi F hf A ha hz
  obtain ⟨L,hL,hfin,hl⟩ := uniformLower hm hi hf
  suffices h : Measure.hausdorffMeasure (m : ℝ) A = 0 by
    simp [H, Measure.smul_apply, h]
  rw [Measure.hausdorffMeasure_apply]
  apply le_zero_iff.mp
  refine iSup₂_le fun δ hδ => ?_
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨d,hd,hdd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let K := ENNReal.ofReal 10 ^ m * L⁻¹
  have hk : K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr hL.ne')
  obtain ⟨O,hao,hop,hou,hsmall⟩ := smallOpen V A ha hz (ε / K) (ENNReal.div_pos he.ne' hk)
  have hcost : K * V.ambientWeight O ≤ ε := by
    rw [mul_comm]
    exact ((ENNReal.lt_div_iff_mul_lt (.inr (ne_top_of_lt hsmall)) (.inl hk)).mp hsmall).le
  let D := min 1 ((d : ℝ) / 10)
  have hd0 : 0 < D := by unfold D; positivity
  have hr : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ D ∧ ball x r ⊆ O := by
    intro x hx
    obtain ⟨s,hs,hsO⟩ := Metric.isOpen_iff.mp hop x (hao hx)
    exact ⟨min s D,lt_min hs hd0,min_le_right _ _,(ball_subset_ball (min_le_left _ _)).trans hsO⟩
  choose! r hr using hr
  obtain ⟨u,hu,hc,hdis,hcov⟩ := fiveBalls A id r D (fun x hx => (hr x hx).1)
    (fun x hx => (hr x hx).2.1)
  let : Encodable u := @Encodable.ofCountable _ hc.to_subtype
  let t : u → Set (E N) := fun i => ball i.val (5 * r i.val)
  have ht : A ⊆ ⋃ i, t i := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_iUnion₂.mpr
      ⟨x,hx,mem_ball_self (hr x hx).1⟩))
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  refine iInf₂_le_of_le (fun j => ⋃ b ∈ decode₂ u j, t b) (by rwa [iUnion_decode₂]) ?_
  refine iInf_le_of_le (fun j => ?_) ?_
  · rw [ediam_iUnion_mem_option]
    refine iSup₂_le fun i _ => (fiveDiam _ _).trans ?_
    have hi' := (hr i.val (hu i.property)).2.1.trans (min_le_right _ _)
    exact (ENNReal.ofReal_le_ofReal (show 10 * r i.val ≤ d by linarith)).trans
      (by simpa using hdd.le)
  rw [tsum_iUnion_decode₂ (fun s : Set (E N) => ⨆ _ : s.Nonempty, ediam s ^ (m : ℝ))
    (by simp) t]
  have hsum : (∑' i : u, V.ballMass i.val (r i.val)) ≤ V.ambientWeight O := by
    unfold ballMass
    rw [← measure_iUnion (f := fun i : u => ball i.val (r i.val)) (fun i j hij => hdis i.property j.property
      (fun h => hij (Subtype.ext h))) (fun _ => measurableSet_ball)]
    exact measure_mono (iUnion_subset fun i => (hr _ (hu i.property)).2.2)
  refine le_trans ?_ ((mul_le_mul_right hsum K).trans hcost)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => iSup_le fun _ => ?_
  have hi' := hu i.property
  obtain ⟨hp,hb,hs⟩ := hr _ hi'
  have hl' := hl _ (ha hi') _ hp (hb.trans (min_le_left _ _)) (hs.trans hou)
  rw [ENNReal.rpow_natCast]
  refine (pow_le_pow_left' (fiveDiam i.val (r i.val)) m).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10), mul_pow, show K = ENNReal.ofReal 10 ^ m * L⁻¹ from rfl,
    mul_assoc]
  apply mul_le_mul_right
  rw [mul_comm L⁻¹, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl hL.ne') (.inl hfin),
    mul_comm]
  exact hl'

private lemma density_lt_two {x : E N} {C b : ℝ≥0∞} (hc : C < 2 * ω m)
    (hu : ∀ᶠ r : ℝ in 𝓝[>] 0, V.ballMass x r ≤ C * ENNReal.ofReal r ^ m)
    (hd : V.HasTheta x b) : b < 2 := by
  have ho : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  refine lt_of_le_of_lt ?_ ((ENNReal.div_lt_iff (.inl ho) (.inl hw)).mpr hc)
  apply le_of_tendsto (show Tendsto (densityRatio m V.ambientWeight x)
    (𝓝[>] 0) (𝓝 b) from hd)
  filter_upwards [hu,self_mem_nhdsWithin] with r hr hp
  have hn := pow_ne_zero m (ENNReal.ofReal_pos.mpr (show 0 < r from hp)).ne'
  unfold densityRatio
  rw [ENNReal.div_le_iff (mul_ne_zero ho hn)
    (ENNReal.mul_ne_top hw (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)),
    ← mul_assoc, ENNReal.div_mul_cancel ho hw]
  exact hr

private lemma one_ae (hm : 1 ≤ m) (hi : V.IsIntegral)
    {a : E N} {R : ℝ} {C : ℝ≥0∞} (hc : C < 2 * ω m)
    (hu : ∀ x ∈ V.relativeSupport ∩ ball a R, ∀ᶠ r : ℝ in 𝓝[>] 0,
      V.ballMass x r ≤ C * ENNReal.ofReal r ^ m)
    (M : Set (E N)) (θ : U → ℝ) (T : E N → G N m) (h : V.Represents M θ T) :
    ∀ᵐ x ∂V.weight, x.val ∈ ball a R → θ x = 1 := by
  obtain ⟨D,w,S,hw,hk⟩ := hi
  have ac : V.weight ≪ surfaceMeasure U m D := by
    rw [hw.weight_eq]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [VarifoldTheory.tangent hm hw, VarifoldTheory.tangent hm h,
    ac.ae_le hk, ac.ae_le hw.1.2.2.2.2.2.2.1, Measure.support_mem_ae (μ := V.weight)]
    with x hx hy hkx hp hs
  intro hb
  have hd : ENNReal.ofReal (θ x) = ENNReal.ofReal (w x) :=
    tendsto_nhds_unique (show Tendsto (densityRatio m V.ambientWeight x.val)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (θ x))) from hy.1) hx.1
  have ht := density_lt_two hc (hu x.val ⟨⟨x,hs,rfl⟩,hb⟩) hx.1
  obtain ⟨k,hk'⟩ := hkx
  rw [hk'] at hp ht hd
  have hk0 : 0 < k := by exact_mod_cast hp
  have hk2 : k < 2 := by simpa using ht
  rw [show k = 1 by omega] at hd
  simp at hd
  exact hd

theorem unit_support_measure : UnitSupportSpec.unit := by
  intro N m U V hm hi F hf a R C hc hu
  have hone := one_ae hm hi hc hu
  refine ⟨?_,hone⟩
  obtain ⟨M,θ,T,h,_⟩ := id hi
  obtain ⟨w,hw,hwmeas,hpos,heq,_⟩ := VarifoldTheory.ambient_data h
  have emb := MeasurableEmbedding.subtype_coe V.property.1.measurableSet
  have he : ∀ᵐ x ∂V.ambientWeight,
      x ∈ V.relativeSupport ∧ (x ∈ ball a R → w x = 1) := by
    rw [ambientWeight, emb.ae_map_iff]
    filter_upwards [hone M θ T h, Measure.support_mem_ae (μ := V.weight)] with x hx hs
    exact ⟨⟨x,hs,rfl⟩,fun hb => (hw x).trans (hx hb)⟩
  rw [heq, ae_withDensity_iff' hwmeas.ennreal_ofReal] at he
  have hs : ∀ᵐ x ∂(H m).restrict M,
      x ∈ V.relativeSupport ∧ (x ∈ ball a R → w x = 1) := by
    filter_upwards [he,hpos] with x hx hp using hx (ENNReal.ofReal_pos.mpr hp).ne'
  have hleft : H m (M \ V.relativeSupport) = 0 := by
    have hl := ae_iff.mp (show ∀ᵐ x ∂(H m).restrict M, x ∈ V.relativeSupport from
      hs.mono fun _ hx => hx.1)
    rw [Measure.restrict_apply₀' h.1.2.1, inter_comm] at hl
    exact hl
  have hright : H m (V.relativeSupport \ M) = 0 := by
    apply hausdorff_null_of_support V hm hi F hf _ sdiff_subset
    exact measure_mono_null (fun x hx => hx.2)
      (ae_iff.mp ((VarifoldTheory.ambient_ac h).ae_le (ae_restrict_mem₀ h.1.2.1)))
  have hsets : M =ᵐ[H m] V.relativeSupport := by
    exact ae_eq_set.mpr ⟨hleft,hright⟩
  have hw1 : (fun x => ENNReal.ofReal (w x)) =ᵐ[((H m).restrict M).restrict (ball a R)] 1 := by
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem measurableSet_ball] with x hx hb
    simp [hx.2 hb]
  rw [heq, restrict_withDensity measurableSet_ball, withDensity_congr_ae hw1,
    withDensity_one, Measure.restrict_congr_set hsets, Measure.restrict_restrict measurableSet_ball,
    inter_comm]

end A056.Varifold
