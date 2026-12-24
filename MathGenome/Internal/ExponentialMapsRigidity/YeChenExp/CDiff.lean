import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDiffDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDiff
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

private theorem measurable_meanNormError {μ : ℂ → ℂ} (hμ : Measurable μ) (t : ℝ) :
    Measurable (fun x => meanNormError μ x t) := by
  let A : Set (ℂ × ℂ) := {p | dist p.2 p.1 < t}
  have hA : MeasurableSet A :=
    measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const
  have hF : Measurable (A.indicator (fun p => ‖μ p.2 - μ p.1‖)) :=
    ((hμ.comp measurable_snd).sub (hμ.comp measurable_fst)).norm.indicator hA
  have hInt := (hF.stronglyMeasurable.integral_prod_right' (ν := planeArea)).measurable
  have hIntegral (x : ℂ) :
      (∫ y in disk x t, ‖μ y - μ x‖ ∂planeArea) =
        ∫ y, A.indicator (fun p => ‖μ p.2 - μ p.1‖) (x, y) ∂planeArea := by
    change (∫ y in ball x t, ‖μ y - μ x‖ ∂planeArea) = _
    rw [← integral_indicator measurableSet_ball]
    rfl
  change Measurable (fun x =>
    (∫ y in disk x t, ‖μ y - μ x‖ ∂planeArea) / (Real.pi * t ^ 2))
  simpa only [hIntegral] using hInt.div_const (Real.pi * t ^ 2)

private theorem meanNormError_congr {μ ν : ℂ → ℂ} (h : μ =ᵐ[planeArea] ν)
    {x : ℂ} (hx : μ x = ν x) (t : ℝ) :
    meanNormError μ x t = meanNormError ν x t := by
  unfold meanNormError Specs.YeChenExp.Field.meanNormError
  congr 1
  apply setIntegral_congr_ae measurableSet_ball
  filter_upwards [h] with y hy _
  rw [hy, hx]

private theorem meanNormError_nonneg (μ : ℂ → ℂ) (x : ℂ) (t : ℝ) :
    0 ≤ meanNormError μ x t := by
  exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)

private theorem meanNormError_le_four {μ : ℂ → ℂ} (hμ : LocallyIntegrable μ planeArea)
    (x : ℂ) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (hs : s ≤ 2 * t) :
    meanNormError μ x t ≤ 4 * meanNormError μ x s := by
  have hloc := hμ.sub (locallyIntegrable_const (μ x))
  have hi : IntegrableOn (fun y => ‖μ y - μ x‖) (disk x s) planeArea :=
    ((hloc.integrableOn_isCompact (isCompact_closedBall x s)).mono_set
      (ball_subset_closedBall : disk x s ⊆ closedBall x s)).norm
  have hle := setIntegral_mono_set hi
    (Eventually.of_forall fun y => norm_nonneg (μ y - μ x))
    (Eventually.of_forall (ball_subset_ball hts : disk x t ⊆ disk x s))
  have hd_t : 0 < Real.pi * t ^ 2 := by positivity
  have hsp : 0 < s := ht.trans_le hts
  have hd_s : 0 < Real.pi * s ^ 2 := by positivity
  have harea : Real.pi * s ^ 2 ≤ 4 * (Real.pi * t ^ 2) := by
    have hsq : s ^ 2 ≤ (2 * t) ^ 2 := by gcongr
    calc
      _ ≤ Real.pi * (2 * t) ^ 2 := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
      _ = _ := by ring
  unfold meanNormError Specs.YeChenExp.Field.meanNormError
  calc
    _ ≤ (∫ y in disk x s, ‖μ y - μ x‖ ∂planeArea) / (Real.pi * t ^ 2) :=
      div_le_div_of_nonneg_right hle hd_t.le
    _ ≤ _ := by
      rw [mul_div, div_le_div_iff₀ hd_t hd_s]
      calc
        _ ≤ (∫ y in disk x s, ‖μ y - μ x‖ ∂planeArea) * (4 * (Real.pi * t ^ 2)) :=
          mul_le_mul_of_nonneg_left harea (integral_nonneg fun _ => norm_nonneg _)
        _ = _ := by ring

private def dyadicRadius (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem dyadicRadius_pos (n : ℕ) : 0 < dyadicRadius n := by
  unfold dyadicRadius
  positivity

private theorem dyadicRadius_tendsto : Tendsto dyadicRadius atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall dyadicRadius_pos⟩

private theorem eventually_meanNormError_lt {μ : ℂ → ℂ} {E : Set ℂ}
    (hμ : LocallyIntegrable μ planeArea)
    (h : TendstoUniformlyOn (fun n x => meanNormError μ x (dyadicRadius n))
      (fun _ => 0) atTop E) :
    ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ E, meanNormError μ x t < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h (ε / 4) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (dyadicRadius_pos N)] with t ht
  have hNle : dyadicRadius N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨n, hn, htn⟩ := exists_nat_pow_near_of_lt_one ht.1 (ht.2.le.trans hNle)
    (show 0 < (1 / 2 : ℝ) by norm_num) (by norm_num)
  change dyadicRadius (n + 1) < t at hn
  change t ≤ dyadicRadius n at htn
  have hratio : dyadicRadius n ≤ 2 * t := by
    rw [dyadicRadius, pow_succ, ← dyadicRadius] at hn
    linarith
  have hNn : N ≤ n := by
    by_contra! hnN
    have hm : dyadicRadius N ≤ dyadicRadius (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnN
    exact (ht.2.trans_le hm).not_gt hn
  intro x hx
  have hsmall := hN n hNn x hx
  rw [dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (meanNormError_nonneg μ x _)] at hsmall
  have hcomp := meanNormError_le_four hμ x ht.1 htn hratio
  linarith

/-- A positive-area subset of the unit-modulus locus contains a compact subset
of positive area on which the coefficient differentiates uniformly. -/
theorem exists_compact_uniform_differentiation :
    Specs.YeChenExp.CDiff.exists_compact_uniform_differentiation_type := by
  intro μ S hμ hbound hS hSpos hunit
  let ν := hμ.mk μ
  have hν : Measurable ν := hμ.measurable_mk
  have hEq : μ =ᵐ[planeArea] ν := hμ.ae_eq_mk
  have hloc : LocallyIntegrable μ planeArea :=
    (locallyIntegrable_const (1 : ℂ)).mono hμ.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hbound x)
  obtain ⟨K, hKS, hK, _, hKpos, hEqK⟩ :=
    exists_positive_compact_subset S (fun x => μ x = ν x) hS hSpos
      (ae_restrict_of_ae hEq)
  have hmean (x : ℂ) (hx : x ∈ K) (t : ℝ) :
      meanNormError μ x t = meanNormError ν x t := meanNormError_congr hEq (hEqK x hx) t
  have hlim : ∀ᵐ x ∂planeArea, x ∈ K →
      Tendsto (fun n => meanNormError ν x (dyadicRadius n)) atTop (𝓝 0) := by
    filter_upwards [ae_lebesgue_point μ hloc] with x hx hxK
    apply (hx.comp dyadicRadius_tendsto).congr
    exact fun n => hmean x hxK (dyadicRadius n)
  obtain ⟨δ, hδ, hδK⟩ := exists_between hKpos
  obtain ⟨T, hTK, hT, hTδ, hUniform⟩ :=
    tendstoUniformlyOn_of_ae_tendsto
      (fun n => (measurable_meanNormError hν (dyadicRadius n)).stronglyMeasurable)
      stronglyMeasurable_const hK.measurableSet hK.measure_lt_top.ne hlim hδ
  have hpositive : 0 < planeArea (K \ T) := by
    rw [measure_sdiff hTK hT.nullMeasurableSet ((hTδ.trans_lt hδK).trans_le le_top).ne]
    exact tsub_pos_of_lt (hTδ.trans_lt hδK)
  obtain ⟨E, hEsub, hE, hEpos⟩ := (hK.measurableSet.diff hT).exists_lt_isCompact hpositive
  have hES : E ⊆ S := fun x hx => hKS (hEsub hx).1
  have hEne : E.Nonempty := by
    by_contra! hempty
    simp [hempty] at hEpos
  have hUniformE : TendstoUniformlyOn (fun n x => meanNormError μ x (dyadicRadius n))
      (fun _ => 0) atTop E := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform ε hε] with n hn x hx
    rw [hmean x (hEsub hx).1]
    exact hn x (hEsub hx)
  have hsmall := eventually_meanNormError_lt hloc hUniformE
  have hbdd : ∀ᶠ t in 𝓝[>] (0 : ℝ), BddAbove ((fun x => meanNormError μ x t) '' E) := by
    filter_upwards [hsmall 1 zero_lt_one] with t ht
    exact ⟨1, fun y hy => by
      rcases hy with ⟨x, hx, hxy⟩
      rw [← hxy]
      exact (ht x hx).le⟩
  refine ⟨E, hES, hEpos, hEne, hE, fun x hx => hunit x (hES hx), hbdd, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hbdd, hsmall (ε / 2) (by positivity)] with t ht hsmall_t
  have hsup_nonneg : 0 ≤ sSup ((fun x => meanNormError μ x t) '' E) := by
    obtain ⟨x, hx⟩ := hEne
    exact (meanNormError_nonneg μ x t).trans (le_csSup ht (mem_image_of_mem _ hx))
  have hsup_le : sSup ((fun x => meanNormError μ x t) '' E) ≤ ε / 2 :=
    csSup_le (hEne.image _) (fun y hy => by
      rcases hy with ⟨x, hx, hxy⟩
      rw [← hxy]
      exact (hsmall_t x hx).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith

end YeChenExp
