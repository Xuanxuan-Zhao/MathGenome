import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Quadrature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory
namespace JointExpansions.AN13.Quadrature

theorem data_perturbation {n : ℕ} (q : Rule n) (u v : Fin n → ℝ) (δ : ℝ)
    (huv : ∀ i, |u i - v i| ≤ δ) :
    |(∑ i, q.weight i * u i) - ∑ i, q.weight i * v i| ≤ δ * ∑ i, |q.weight i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (huv i) (abs_nonneg _)

theorem positive_prefactor {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    {a b : ℝ} (h : onInterval μ q a b) (V : Submodule ℝ C(Set.Icc a b, ℝ))
    (hex : exactOnInterval μ q h.1 V) (hone : 1 ∈ V) (hw : ∀ i, 0 ≤ q.weight i) :
    mass μ + (∑ i, |q.weight i|) = 2 * mass μ := by
  have he := hex 1 hone
  change (∫ _ : ℝ, (1 : ℝ) ∂μ) = ∑ i, q.weight i * 1 at he
  simp only [integral_const, smul_eq_mul, mul_one] at he
  simp only [abs_of_nonneg (hw _), ← he, two_mul]
  rfl

private theorem rep_bound {a b : ℝ} (h : a < b) (f : C(Set.Icc a b, ℝ)) (x : ℝ) :
    ‖representative h f x‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm (Set.projIcc a b h.le x)

private theorem rep_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a b : ℝ} (h : a < b) (f : C(Set.Icc a b, ℝ)) :
    Integrable (representative h f) μ :=
  Integrable.of_bound (ContinuousMap.IccExtend h.le f).continuous.aestronglyMeasurable
    ‖f‖ (Filter.Eventually.of_forall (rep_bound h f))

theorem stability {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] (q : Rule n)
    {a b : ℝ} (h : onInterval μ q a b) (V : Submodule ℝ C(Set.Icc a b, ℝ))
    (hex : exactOnInterval μ q h.1 V) (f : C(Set.Icc a b, ℝ)) :
    |integral μ (representative h.1 f) - evaluate q (representative h.1 f)| ≤
      (mass μ + ∑ i, |q.weight i|) * Metric.infDist f (V : Set C(Set.Icc a b, ℝ)) := by
  let K := mass μ + ∑ i, |q.weight i|
  have bound (v : C(Set.Icc a b, ℝ)) (hv : v ∈ V) :
      |integral μ (representative h.1 f) - evaluate q (representative h.1 f)| ≤
        K * dist f v := by
    have hi : |integral μ (representative h.1 f) - integral μ (representative h.1 v)| ≤
        ‖f - v‖ * mass μ := by
      unfold integral Spec.integral
      rw [← integral_sub (rep_integrable μ _ f) (rep_integrable μ _ v), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
        (fun x => rep_bound h.1 (f - v) x))
    have hq := data_perturbation q (fun i => representative h.1 f (q.node i))
      (fun i => representative h.1 v (q.node i)) ‖f - v‖ (fun i => by
        rw [← Real.norm_eq_abs]
        exact rep_bound h.1 (f - v) (q.node i))
    have he : integral μ (representative h.1 v) = evaluate q (representative h.1 v) := hex v hv
    rw [he] at hi
    rw [dist_eq_norm, mul_comm K]
    unfold K
    rw [mul_add]
    refine (abs_sub_le _ (evaluate q (representative h.1 v)) _).trans (add_le_add hi ?_)
    rw [abs_sub_comm]
    exact hq
  have hk : 0 ≤ K := add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rcases hk.eq_or_lt with hz | hp
  · have hzero := bound 0 V.zero_mem
    change _ ≤ K * _
    rw [← hz, zero_mul] at hzero ⊢
    exact hzero
  · apply (div_le_iff₀' hp).mp
    exact (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv => (div_le_iff₀' hp).mpr (bound v hv)

end JointExpansions.AN13.Quadrature
