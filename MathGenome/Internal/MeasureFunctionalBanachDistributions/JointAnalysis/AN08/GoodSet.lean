import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GoodSet
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D02_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.VectorImage
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

open MeasureTheory Set
namespace JointAnalysis.AN08
open Specs.JointAnalysis.AN08 (normalizedAverages)

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {ν : Measure Ω} [IsFiniteMeasure ν] {m : VectorMeasure Ω X}

lemma normalizedAverages_bounded (hm : m.variation ≤ ν) (E : Set Ω) :
    Bornology.IsBounded (normalizedAverages ν m E) := by
  refine (Metric.isBounded_closedBall (x := (0 : X)) (r := 1)).subset ?_
  rintro _ ⟨A, _, _, hA, rfl⟩
  have hp : 0 < ν.real A := ENNReal.toReal_pos hA.ne' (measure_ne_top ν A)
  have hn : ‖m A‖ ≤ ν.real A := by
    simpa only [toReal_enorm, Measure.real] using ENNReal.toReal_mono (measure_ne_top ν A)
      ((m.enorm_measure_le_variation A).trans (hm A))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hp, mul_one]
  exact hn

private lemma strict_mean {g : Ω → ℝ} (hg : Integrable g ν) {α : ℝ} {A : Set Ω}
    (ha : MeasurableSet A) (hp : 0 < ν A) (hs : ∀ x ∈ A, α < g x) :
    ν.real A * α < ∫ x in A, g x ∂ν := by
  have hi : IntegrableOn (fun x => g x - α) A ν := hg.restrict.sub (integrable_const α)
  have hn : 0 ≤ᵐ[ν.restrict A] (fun x => g x - α) := by
    filter_upwards [ae_restrict_mem ha] with x hx
    exact (sub_pos.mpr (hs x hx)).le
  rw [← sub_pos, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hg.restrict (integrable_const α),
    setIntegral_pos_iff_support_of_nonneg_ae hn hi]
  exact hp.trans_le (measure_mono fun x hx => ⟨(sub_pos.mpr (hs x hx)).ne', hx⟩)

private lemma superlevel_pos {g : Ω → ℝ} (hg : Integrable g ν) {α : ℝ}
    {A E : Set Ω} (ha : MeasurableSet A) (hs : A ⊆ E)
    (h : ν.real A * α < ∫ x in A, g x ∂ν) :
    0 < ν (E ∩ {x | α < g x}) := by
  by_contra! hz
  have hle : ∀ᵐ x ∂ν.restrict A, g x ≤ α := by
    rw [ae_restrict_iff' ha, ae_iff]
    refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp hz)
    intro x hx
    change ¬ (x ∈ A → g x ≤ α) at hx
    push Not at hx
    exact ⟨hs hx.1, hx.2⟩
  apply h.not_ge
  simpa only [setIntegral_const, smul_eq_mul] using
    (integral_mono_ae hg.restrict (integrable_const α) hle)

theorem existsGoodSet : Specs.JointAnalysis.AN08.ExistsGoodSet := by
  intro Ω _ X _ _ hd ν _ m hm ε hε E hE hp
  have hn : (normalizedAverages ν m E).Nonempty :=
    ⟨_, E, Subset.rfl, hE, hp, rfl⟩
  have hb := normalizedAverages_bounded hm E
  obtain ⟨φ, α, hα, hdiam⟩ := (dentableOfClosedConvex hd _ hn hb).2.2 ε hε
  have hac : (VectorMeasure.mapRangeL φ m).variation ≪ ν := by
    apply Measure.AbsolutelyContinuous.mk
    intro A ha hz
    have hz' : m.variation A = 0 := hm.absolutelyContinuous hz
    exact nonpos_iff_eq_zero.mp (by
      simpa only [hz', mul_zero] using AN03.VectorImage.variation_le φ m A ha)
  obtain ⟨g, hg, _⟩ := AN03.C03_05.rn_signed ν _ hac
  have hi := memLp_one_iff_integrable.mp (Lp.memLp g)
  have test (A : Set Ω) (ha : MeasurableSet A) (hpos : 0 < ν A) :
      α < φ ((ν.real A)⁻¹ • m A) ↔ ν.real A * α < ∫ x in A, g x ∂ν := by
    have hr : φ (m A) = ∫ x in A, g x ∂ν := (hg A ha).1
    rw [map_smul, smul_eq_mul, hr, lt_inv_mul_iff₀
      (show 0 < ν.real A from ENNReal.toReal_pos hpos.ne' (measure_ne_top ν A))]
  obtain ⟨_, ⟨_, ⟨A, hs, ha, hpos, rfl⟩, rfl⟩, ht⟩ :=
    exists_lt_of_lt_csSup (hn.image φ) hα
  refine ⟨E ∩ {x | α < g x}, inter_subset_left,
    hE.inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable g).measurable),
    superlevel_pos hi ha hs ((test A ha hpos).mp ht), ?_⟩
  refine lt_of_le_of_lt (Metric.diam_mono ?_ (hb.subset fun _ hx => hx.1)) hdiam
  rintro _ ⟨B, hB, hmeas, hposB, rfl⟩
  exact ⟨⟨B, hB.trans inter_subset_left, hmeas, hposB, rfl⟩,
    (test B hmeas hposB).mpr (strict_mean hi hmeas hposB fun _ hx => (hB hx).2)⟩

end JointAnalysis.AN08
