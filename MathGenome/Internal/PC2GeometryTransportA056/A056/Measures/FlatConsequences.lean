import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DensityData
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Measure.Regular
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
noncomputable section
namespace A056
variable {n m : ℕ}

namespace Flat
private lemma cutoff {K U : Set (E n)} (hk : IsCompact K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ f : E n → ℝ, Continuous f ∧ HasCompactSupport f ∧
      ∀ μ : Measure (E n), IsFiniteMeasureOnCompacts μ →
      μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) ∧ ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ U := by
  obtain ⟨f,h1,h0,hs,hb⟩ := exists_continuous_one_zero_of_isCompact hk hu.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr h)
  refine ⟨f,f.continuous,hs,fun μ hμ => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal (f.continuous.integrable_of_hasCompactSupport hs)
    (Eventually.of_forall fun x => (hb x).1)]
  constructor
  · rw [← lintegral_indicator_one hk.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx, show f x = 1 from h1 hx]
    · simp [hx]
  · rw [← lintegral_indicator_one hu.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using ENNReal.ofReal_le_ofReal (hb x).2
    · simp [hx, show f x = 0 from h0 hx]

variable {ν : ℝ → Measure (E n)} {ρ : Measure (E n)} [IsFiniteMeasureOnCompacts ρ]
  (hf : ∀ r, 0 < r → IsFiniteMeasureOnCompacts (ν r))
  (ht : tendstoOnCompactTests ν (𝓝[>] 0) ρ)
include hf ht in
lemma upper {K : Set (E n)} (hk : IsCompact K) {b} (hb : ρ K < b) :
    ∀ᶠ r in 𝓝[>] 0, ν r K < b := by
  obtain ⟨U,h,hu,hb'⟩ := K.exists_isOpen_lt_of_lt b hb
  obtain ⟨f,hc,hs,H⟩ := cutoff hk hu h
  filter_upwards [self_mem_nhdsWithin, ((ENNReal.continuous_ofReal.tendsto _).comp (ht f hc hs)).eventually
    (gt_mem_nhds ((H ρ inferInstance).2.trans_lt hb'))] with r hr h'
  exact (H _ (hf r hr)).1.trans_lt h'

include hf ht in
lemma lower {U : Set (E n)} (hu : IsOpen U) {b} (hb : b < ρ U) :
    ∀ᶠ r in 𝓝[>] 0, b < ν r U := by
  obtain ⟨K,h,hk,hb'⟩ := hu.exists_lt_isCompact hb
  obtain ⟨f,hc,hs,H⟩ := cutoff hk hu h
  filter_upwards [self_mem_nhdsWithin, ((ENNReal.continuous_ofReal.tendsto _).comp (ht f hc hs)).eventually
    (lt_mem_nhds (hb'.trans_le (H ρ inferInstance).1))] with r hr h'
  exact lt_of_lt_of_le h' (H _ (hf r hr)).2

lemma coordinates (P : G n m) :
    ∃ f : E m →ₗᵢ[ℝ] E n, range f = (planeSubspace P : Set (E n)) ∧
      (H m).restrict (planeSubspace P : Set (E n)) = (euclideanVolume m).map f := by
  have hd : Module.finrank ℝ (planeSubspace P) = m := P.property.2
  let e := ((stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hd)).repr.symm
  let f := (planeSubspace P).subtypeₗᵢ.comp e.toLinearIsometry
  have he : range f = (planeSubspace P : Set (E n)) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e z).property
    · intro hy
      obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  refine ⟨f,he,?_⟩
  ext s hs
  rw [Measure.restrict_apply hs, ← he, ← image_preimage_eq_inter_range,
    Measure.map_apply f.continuous.measurable hs]
  exact (H_affineIsometry_image f.toAffineIsometry _).trans (lebesgueVolume_apply _)

lemma finiteBlow (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] (x : E n)
    (m : ℕ) (r : ℝ) (hr : 0 < r) : IsFiniteMeasureOnCompacts (blowUp m μ x r) := by
  have hc : Continuous (η x r) := by unfold η; fun_prop
  have : IsFiniteMeasureOnCompacts (μ.map (η x r)) := by
    constructor
    intro K hK
    rw [Measure.map_apply hc.measurable hK.measurableSet]
    apply lt_of_le_of_lt _ ((hK.image (show Continuous (fun z => r • z + x) by fun_prop)).measure_lt_top (μ := μ))
    apply measure_mono
    intro y hy
    exact ⟨η x r y,hy,by simp [η, smul_inv_smul₀ hr.ne']⟩
  exact IsFiniteMeasureOnCompacts.smul _ (ENNReal.inv_ne_top.mpr
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'))

lemma preBall (x : E n) {r : ℝ} (hr : 0 < r) :
    η x r ⁻¹' ball 0 1 = ball x r := by
  ext y
  simp [η, mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr, inv_mul_lt_iff₀ hr]

lemma openCone (P : G n m) (a : ℝ) : IsOpen (X 0 P a) :=
  (isOpen_ne_fun (continuous_id (X := E n)) (continuous_const (y := (0 : E n)))).inter
    (isOpen_lt (f := fun y => ‖perpProj P (y - 0)‖) (g := fun y => a * ‖y - 0‖) (by fun_prop) (by fun_prop))

lemma preCone (x : E n) (P : G n m) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    η x r ⁻¹' X 0 P a = X x P a := by
  ext y
  simp [X, η, hr.ne', sub_eq_zero, norm_smul, abs_of_pos hr]
  intro _
  rw [mul_left_comm a, mul_lt_mul_iff_right₀ (inv_pos.mpr hr)]

lemma coneMass (μ : Measure (E n)) (x : E n) (P : G n m) (a : ℝ) :
    (fun r => blowUp m μ x r (ball 0 1 \ X 0 P a)) =ᶠ[𝓝[>] 0]
      (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x P a)) := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hc : Continuous (η x r) := by unfold η; fun_prop
  simp only [blowUp,Measure.smul_apply, smul_eq_mul,
    Measure.map_apply hc.measurable (measurableSet_ball.diff (openCone P a).measurableSet),
    preimage_sdiff, preBall x hr, preCone x P a hr]

lemma perpZero (P : G n m) (y : E n) : perpProj P y = 0 ↔ y ∈ planeSubspace P := by
  change y - P.val y = 0 ↔ _
  rw [sub_eq_zero, eq_comm, plane_projection P, Submodule.starProjection_eq_self_iff]

lemma outsideNull (hm : 1 ≤ m) (P : G n m) {a : ℝ} (ha : 0 < a)
    (f : E m →ₗᵢ[ℝ] E n) (he : range f = (planeSubspace P : Set (E n))) :
    euclideanVolume m (f ⁻¹' (closedBall 0 1 \ X 0 P a)) = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  apply measure_mono_null _ (measure_singleton (μ := euclideanVolume m) (0 : E m))
  intro z hz
  by_contra h
  have hn : f z ≠ 0 := fun e => h (f.injective (e.trans (map_zero f).symm))
  have hy : f z ∈ (planeSubspace P : Set (E n)) := by rw [← he]; exact ⟨z,rfl⟩
  exact hz.2 ⟨hn,by simpa [(perpZero P _).mpr hy] using mul_pos ha (norm_pos_iff.mpr hn)⟩

lemma densityOfBall (μ : Measure (E n)) (x : E n) (c : ℝ≥0∞)
    (h : Tendsto (fun r => blowUp m μ x r (ball 0 1)) (𝓝[>] 0) (𝓝 (c * ω m))) :
    hasDensity m μ x c := by
  have hd := ENNReal.Tendsto.div_const h (Or.inr (ω_pos m).ne')
  rw [ENNReal.mul_div_cancel_right (ω_pos m).ne' (ω_lt_top m).ne] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hc : Continuous (η x r) := by unfold η; fun_prop
  simp only [densityRatio,blowUp,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hc.measurable measurableSet_ball, preBall x hr, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ω_pos m).ne') (Or.inl (ω_lt_top m).ne), mul_assoc]

lemma separate (Q : G n m) {y : E n} (hy : y ∉ planeSubspace Q) :
    ∃ (t a : ℝ), 0 < a ∧ a < 1 ∧ t • y ∈ ball (0 : E n) 1 ∧
      a * ‖t • y‖ < ‖perpProj Q (t • y)‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (fun h => hy (h.symm ▸ (planeSubspace Q).zero_mem))
  obtain ⟨t,ht,ht'⟩ := exists_between (one_div_pos.mpr hn)
  have hp : 0 < ‖perpProj Q (t • y)‖ := by
    rw [map_smul,norm_smul]
    exact mul_pos (norm_pos_iff.mpr ht.ne') (norm_pos_iff.mpr (mt (perpZero Q y).mp hy))
  have ht0 : 0 < ‖t • y‖ := by rw [norm_smul]; exact mul_pos (norm_pos_iff.mpr ht.ne') hn
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min one_pos (div_pos hp ht0))
  refine ⟨t,a,ha,(lt_min_iff.mp ha').1,?_,(lt_div_iff₀ ht0).mp (lt_min_iff.mp ha').2⟩
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  exact (lt_div_iff₀ hn).mp ht'

include hf ht in
lemma uniquePlane (P Q : G n m)
    (hp : ∀ U : Set (E n), IsOpen U → ∀ y ∈ planeSubspace P, y ∈ U → 0 < ρ U)
    (hq : ∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun r => ν r (ball 0 1 \ X 0 Q a)) (𝓝[>] 0) (𝓝 0)) : Q = P := by
  suffices h : planeSubspace P ≤ planeSubspace Q by
    have he := Submodule.eq_of_le_of_finrank_eq h (P.property.2.trans Q.property.2.symm)
    apply Subtype.ext
    rw [plane_projection P, plane_projection Q, he]
  intro y hy
  by_contra hn
  obtain ⟨t,a,ha,ha',hb,hs⟩ := separate Q hn
  let U := ball (0 : E n) 1 ∩ {z | a * ‖z‖ < ‖perpProj Q z‖}
  have hu : IsOpen U := isOpen_ball.inter (isOpen_lt
    (f := fun z => a * ‖z‖) (g := fun z => ‖perpProj Q z‖) (by fun_prop) (by fun_prop))
  obtain ⟨b,hb0,hb'⟩ := exists_between (hp U hu _ ((planeSubspace P).smul_mem t hy) ⟨hb,hs⟩)
  obtain ⟨r,hr,hr'⟩ := ((lower hf ht hu hb').and ((hq a ha ha').eventually
    (gt_mem_nhds hb0))).exists
  apply (lt_asymm hr)
  refine lt_of_le_of_lt (measure_mono ?_) hr'
  intro z hz
  exact ⟨hz.1,fun hx => hz.2.not_ge (by simpa using hx.2.le)⟩
end Flat
open Flat
theorem flatConsequences :
  ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
  ∀ (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] (x : E n) (P : G n m)
    (c : ℝ≥0∞), 0 < c → c < ∞ →
    tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
      (c • (H m).restrict (planeSubspace P : Set (E n))) →
    hasDensity m μ x c ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x P a))
        (𝓝[>] 0) (𝓝 0)) ∧
    ∀ Q : G n m, (∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x Q a))
        (𝓝[>] 0) (𝓝 0)) → Q = P := by
  intro n m hm _ μ hμ x P c hc hc' ht
  obtain ⟨f,he,hmap⟩ := coordinates P
  rw [hmap] at ht
  let ρ := c • (euclideanVolume m).map f
  have hmfin : IsFiniteMeasureOnCompacts ((euclideanVolume m).map f) := by
    constructor
    intro K hK
    rw [Measure.map_apply f.continuous.measurable hK.measurableSet]
    exact (f.isometry.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  have hfin : IsFiniteMeasureOnCompacts ρ := IsFiniteMeasureOnCompacts.smul _ hc'.ne
  change tendstoOnCompactTests _ _ ρ at ht
  have hρ (s : Set (E n)) : ρ s = c * euclideanVolume m (f ⁻¹' s) := by
    unfold ρ
    rw [Measure.smul_apply,
      f.isometry.isClosedEmbedding.measurableEmbedding.map_apply]
    rfl
  have hf := finiteBlow μ x m
  refine ⟨densityOfBall μ x c ?_,?_,?_⟩
  · have ho : ρ (ball 0 1) = c * ω m := by
      have h : f ⁻¹' ball 0 1 = ball 0 1 := by ext; simp [mem_ball]
      rw [hρ,h]
      rfl
    have hk : ρ (closedBall 0 1) = c * ω m := by
      have h : f ⁻¹' closedBall 0 1 = closedBall 0 1 := by ext; simp [mem_closedBall]
      rw [hρ,h,← lebesgueVolume_apply,(lebesgueVolume_unitBalls _).2]
    apply tendsto_order.2
    constructor
    · intro b hb
      exact lower hf ht isOpen_ball (ho.symm ▸ hb)
    · intro b hb
      filter_upwards [upper hf ht (isCompact_closedBall 0 1) (hk.trans_lt hb)] with r hr
      exact lt_of_le_of_lt (measure_mono ball_subset_closedBall) hr
  · intro a ha
    apply Tendsto.congr' (coneMass μ x P a)
    have hk : IsCompact (closedBall (0 : E n) 1 \ X 0 P a) :=
      (isCompact_closedBall _ _).inter_right (openCone P a).isClosed_compl
    have hz : ρ (closedBall 0 1 \ X 0 P a) = 0 := by
      rw [hρ,outsideNull hm P ha f he,mul_zero]
    apply tendsto_order.2
    refine ⟨fun b hb => (not_lt_of_ge bot_le hb).elim,fun b hb => ?_⟩
    filter_upwards [upper hf ht hk (hz.trans_lt hb)] with r hr
    exact lt_of_le_of_lt (measure_mono (show ball (0 : E n) 1 \ X 0 P a ⊆ closedBall 0 1 \ X 0 P a from fun _ h => ⟨ball_subset_closedBall h.1,h.2⟩)) hr
  · intro Q hq
    apply uniquePlane hf ht P Q
    · intro U hu y hy hyU
      rw [hρ]
      obtain ⟨z,rfl⟩ := (show y ∈ range f by rw [he]; exact hy)
      exact ENNReal.mul_pos hc.ne' ((hu.preimage f.continuous).measure_pos _ ⟨z,hyU⟩).ne'
    · intro a ha ha'
      exact (hq a ha ha').congr' (coneMass μ x Q a).symm
end A056
