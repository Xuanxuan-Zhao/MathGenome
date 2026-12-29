import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.PositiveSecant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Filter SingleVariableAnalysis
open scoped Topology ENNReal

namespace FourVolumes.AN01

-- At n = 0 the formal derivative term is zero.
theorem positiveEndpointDerivative :
  ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R → (∀ n, 0 ≤ a n) →
    RealSeriesConverges (fun n => a n * R ^ n) →
    let F := fun x : ℝ => ∑' n, a n * x ^ n
    let d := fun n : ℕ => n * a n * R ^ (n - 1)
    let q := fun x : ℝ => (F R - F x) / (R - x)
    Tendsto (fun x => ENNReal.ofReal (q x)) (𝓝[<] R) (𝓝 (∑' n, ENNReal.ofReal (d n))) ∧
    ((∃ L, HasDerivWithinAt F L (Set.Iic R) R) ↔ RealSeriesConverges d) ∧
    (∀ L, RealSeriesHasSum d L → HasDerivWithinAt F L (Set.Iic R) R) ∧
    (¬ RealSeriesConverges d → Tendsto q (𝓝[<] R) atTop) := by
  intro a R hR ha hs F d q
  let t := fun (n : ℕ) (x : ℝ) => a n * ∑ j ∈ Finset.range n, x ^ j * R ^ (n - 1 - j)
  have hd : ∀ n, 0 ≤ d n := fun n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (ha n)) (pow_nonneg hR.le _)
  have hq : ∀ᶠ x in 𝓝[<] R, HasSum (fun n => t n x) (q x) ∧
      ∀ n, 0 ≤ t n x ∧ t n x ≤ d n := by
    filter_upwards [Ioo_mem_nhdsLT hR] with x hx
    have hb := positiveSecant_bounds a R hR ha x hx.1.le hx.2.le
    exact ⟨real_nonnegative_hasSum_of_series _ (fun n => (hb n).1) _
      (positiveSecant_hasSum a R hR ha hs x hx.1.le hx.2), hb⟩
  have lower (B : ℝ) (N : ℕ) (h : B < ∑ n ∈ Finset.range N, d n) :
      ∀ᶠ x in 𝓝[<] R, B < q x := by
    have ht : Tendsto (fun x => ∑ n ∈ Finset.range N, t n x) (𝓝[<] R)
        (𝓝 (∑ n ∈ Finset.range N, d n)) :=
      tendsto_finsetSum _ (fun n _ => positiveSecant_tendsto a R n)
    filter_upwards [hq, ht.eventually (lt_mem_nhds h)] with x hx hlt
    exact lt_of_lt_of_le hlt (sum_le_hasSum _ (fun i _ => (hx.2 i).1) hx.1)
  have finite (L : ℝ) (hL : RealSeriesHasSum d L) : Tendsto q (𝓝[<] R) (𝓝 L) := by
    have h := real_nonnegative_hasSum_of_series d hd L hL
    apply tendsto_order.2
    constructor
    · intro B hB
      obtain ⟨N, hN⟩ := (h.tendsto_sum_nat.eventually (lt_mem_nhds hB)).exists
      exact lower B N hN
    · intro B hB
      filter_upwards [hq] with x hx
      exact lt_of_le_of_lt (hasSum_le (fun i => (hx.2 i).2) hx.1 h) hB
  have unbounded (h : ¬ RealSeriesConverges d) :
      Tendsto (fun N => ∑ n ∈ Finset.range N, d n) atTop atTop := by
    apply (not_summable_iff_tendsto_nat_atTop_of_nonneg hd).mp
    exact fun H => h ⟨_, real_series_hasSum_of_hasSum _ _ H.hasSum⟩
  have infinite (h : ¬ RealSeriesConverges d) : Tendsto q (𝓝[<] R) atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨N, hN⟩ := ((unbounded h).eventually (eventually_gt_atTop B)).exists
    exact (lower B N hN).mono fun _ hx => hx.le
  have deriv (L : ℝ) : HasDerivWithinAt F L (Set.Iic R) R ↔
      Tendsto q (𝓝[<] R) (𝓝 L) := by
    have heq : slope F R = q := by
      funext x
      rw [slope_comm, slope_def_field]
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right, heq]
  refine ⟨?_, ?_, fun L hL => (deriv L).2 (finite L hL), infinite⟩
  · by_cases h : RealSeriesConverges d
    · obtain ⟨L, hL⟩ := h
      have H := real_nonnegative_hasSum_of_series d hd L hL
      rw [← ENNReal.ofReal_tsum_of_nonneg hd H.summable, H.tsum_eq]
      exact ENNReal.tendsto_ofReal (finite L hL)
    · have H : Tendsto (fun N => ENNReal.ofReal (∑ n ∈ Finset.range N, d n))
          atTop (𝓝 (∑' n, ENNReal.ofReal (d n))) := by
        simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hd i)]
        exact ENNReal.summable.hasSum.tendsto_sum_nat
      rw [tendsto_nhds_unique H (ENNReal.tendsto_ofReal_atTop.comp (unbounded h))]
      exact ENNReal.tendsto_ofReal_atTop.comp (infinite h)
  · constructor
    · rintro ⟨L, hL⟩
      by_contra h
      exact not_tendsto_atTop_of_tendsto_nhds ((deriv L).1 hL) (infinite h)
    · rintro ⟨L, hL⟩
      exact ⟨L, (deriv L).2 (finite L hL)⟩

end FourVolumes.AN01
