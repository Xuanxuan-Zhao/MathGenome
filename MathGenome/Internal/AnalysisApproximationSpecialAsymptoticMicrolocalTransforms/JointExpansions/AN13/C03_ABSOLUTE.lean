import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_ABSOLUTE
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace JointExpansions.AN13

/-- AN-13, Lemma 3.1. Weierstrass approximation also applies when the endpoints coincide. -/
theorem absolutePolynomialApproximation (M : ℝ) (_hM : 0 ≤ M) :
    ∃ p : ℕ → Polynomial ℝ,
      TendstoUniformlyOn (fun n t => (p n).eval t) (fun t => |t|)
        Filter.atTop (Set.Icc (-M) M) := by
  have approx (n : ℕ) := exists_polynomial_near_of_continuousOn (-M) M
    (fun t : ℝ => |t|) continuous_abs.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => (approx n).choose, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  apply ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε).mono
  intro n hn t ht
  rw [dist_comm, Real.dist_eq]
  exact lt_trans ((approx n).choose_spec t ht) hn

end JointExpansions.AN13
