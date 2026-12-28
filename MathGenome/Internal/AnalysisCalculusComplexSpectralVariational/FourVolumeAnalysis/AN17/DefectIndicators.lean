import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectIndicators
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ContDiff Set
namespace FourVolumeAnalysis.AN17

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {φ : X → ℝ}

private lemma lowerBound (ν : Measure X) [IsFiniteMeasure ν] {K : Set X}
    (hK : MeasurableSet K) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hone : ∀ x, x ∈ K ↔ φ x = 1) {q : ℝ} (hq0 : 0 < q) :
    ν.real K ≤ ∫ x, |φ x| ^ q ∂ν := by
    rw [← integral_indicator_one hK]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hK)
      ((hφ.abs.rpow_const (p := q) (fun _ => Or.inr hq0.le)).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun y : ℝ => |y| ^ q) (by simp [Real.zero_rpow hq0.ne'])))
    intro x
    by_cases hx : x ∈ K
    · simp [hx, (hone x).mp hx]
    · simp only [indicator_of_notMem hx]
      positivity

omit [TopologicalSpace X] [BorelSpace X] in
private lemma upperBound (μ : Measure X) [IsFiniteMeasure μ] {U : Set X}
    (hU : MeasurableSet U)
    (hrange : range φ ⊆ Icc 0 1) (hsupp : Function.support φ ⊆ U) :
    (∫ x, |φ x| ^ 2 ∂μ) ≤ μ.real U := by
    rw [← integral_indicator_one hU]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg |φ x|)
      ((integrable_const (1 : ℝ)).indicator hU) (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · obtain ⟨ha, hb⟩ := hrange (mem_range_self x)
      simp only [indicator_of_mem hx, Pi.one_apply, abs_of_nonneg ha]
      exact pow_le_one₀ ha hb
    · have hz : φ x = 0 := by
        by_contra hn
        have hm : x ∈ Function.support φ := hn
        exact hx (hsupp hm)
      simp [hx, hz]

end

theorem defectIndicators :
  ∀ {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∃ K, IsCompact K ∧ μ Kᶜ = 0 ∧ ν Kᶜ = 0) →
    ∀ {q S : ℝ}, 2 < q → 0 < S →
    (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      S * (∫ x, |φ x| ^ q ∂ν) ^ (2 / q) ≤ ∫ x, |φ x| ^ 2 ∂μ) →
    ∀ F, MeasurableSet F → ν.real F ≤ S ^ (-(q / 2)) * μ.real F ^ (q / 2) := by
  intro d μ ν _ _ _ q S hq hS test F hF
  have hq0 : 0 < q := lt_trans (by norm_num : (0 : ℝ) < 2) hq
  by_contra! hbad
  obtain ⟨K, hKF, hK, hmass⟩ := hF.exists_lt_isCompact_of_ne_top
    (measure_ne_top ν F)
    ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top ν F)).2 hbad)
  have hstrict : S ^ (-(q / 2)) * μ.real F ^ (q / 2) < ν.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top ν K)).1 hmass
  have hgap : μ.real F < S * ν.real K ^ (2 / q) := by
    by_contra! h
    have hdiv := (le_div_iff₀' hS).2 h
    have hp := Real.rpow_le_rpow (by positivity) hdiv (show 0 ≤ q / 2 by positivity)
    rw [← Real.rpow_mul measureReal_nonneg, show 2 / q * (q / 2) = 1 by field_simp,
      Real.rpow_one, Real.div_rpow measureReal_nonneg hS.le, div_eq_inv_mul,
      ← Real.rpow_neg hS.le] at hp
    exact hstrict.not_ge hp
  obtain ⟨U, hFU, hU, hsmall⟩ := F.exists_isOpen_lt_of_lt _
    ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ F)).2 hgap)
  have hsmall' : μ.real U < S * ν.real K ^ (2 / q) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ U)).1 hsmall
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  obtain ⟨φ, hφ, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (hU.inter Metric.isOpen_ball)
      hK.isClosed (subset_inter (hKF.trans hFU) hr)
  have hc : HasCompactSupport φ := by
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset
      (isClosed_tsupport φ)
    rw [tsupport, hsupp]
    exact closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hlo := lowerBound ν hK.measurableSet hφ.continuous hc hone hq0
  have hhi := upperBound μ hU.measurableSet hrange
    (hsupp.subset.trans inter_subset_left)
  exact hsmall'.not_ge ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg hlo (by positivity : 0 ≤ 2 / q)) hS.le).trans
      ((test φ hφ hc).trans hhi))

end FourVolumeAnalysis.AN17
