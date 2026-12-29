import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_ACTIVE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_DISTANCE_DUAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SignedHull
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Improve

namespace JointExpansions.AN13

theorem isBest_of_certificate {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {f v : C(K, ℝ)}
    (hv : v ∈ V) (hc : HasCertificate V (f - v)) : IsBest f V v := by
  let e := f - v
  change HasCertificate V e at hc
  obtain ⟨he, s, x, w, _, _, hx, hw, hs, ha⟩ := hc
  let L : C(K, ℝ) →L[ℝ] ℝ := ∑ j, (w j * activeSign e (x j)) •
    (ContinuousMap.evalCLM ℝ (x j) : C(K, ℝ) →L[ℝ] ℝ)
  have eval (g : C(K, ℝ)) : L g = ∑ j, w j * activeSign e (x j) * g (x j) := by
    simp [L]
  have bound : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro g
    rw [eval, ← hs]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (hw j),
      Real.norm_eq_abs, Extrema.abs_activeSign he (hx j), mul_one]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (hw j).le
  have ann (g) (hg : g ∈ V) : L g = 0 := (eval g).trans (ha g hg)
  have att : L e = ‖e‖ := by
    rw [eval]
    calc
      _ = ∑ j, w j * ‖e‖ := by
        apply Finset.sum_congr rfl
        intro j _
        have hj : |e (x j)| = ‖e‖ := hx j
        rw [mul_assoc, activeSign, div_mul_eq_mul_div, ← sq, ← sq_abs, hj,
          sq, mul_div_cancel_right₀ _ he.ne']
      _ = ‖e‖ := by rw [← Finset.sum_mul, hs, one_mul]
  have hf : ‖L f‖ = ‖e‖ := by
    change L (f - v) = ‖e‖ at att
    rw [map_sub, ann v hv, sub_zero] at att
    rw [att, Real.norm_eq_abs, abs_of_pos he]
  exact ⟨hv, le_antisymm ((distanceDual V f).1.2 ⟨L, bound, ann, hf⟩)
    (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hv)⟩

theorem active : Expected.active := by
  intro K _ _ _ _ V _ d b f v hd hv he
  have forward (hb : IsBest f V v) : 0 ∈ signedHull b (f - v) := by
    by_contra h0
    obtain ⟨h, hh, hp⟩ := SignedHull.exists_positive_of_zero_notMem b (f - v) hd he h0
    obtain ⟨c, τ, hc, hτ, hi⟩ := uniformImprovement (f - v) h he (by
      intro x hx
      have p := hp x hx
      rw [activeSign, div_mul_eq_mul_div] at p
      simpa only [zero_mul] using (lt_div_iff₀ he).mp p)
    obtain ⟨t, ht, ht'⟩ := exists_between hτ
    have hm := ((isBest_iff f V v).mp hb).2 _ (V.add_mem hv (V.smul_mem t hh))
    rw [← sub_sub] at hm
    exact (not_lt_of_ge hm) ((hi t ht ht').trans_lt (sub_lt_self _ (mul_pos hc ht)))
  have cert := SignedHull.certificate_of_zero_mem b (f - v) hd he
  exact ⟨⟨forward, fun h => isBest_of_certificate hv (cert h)⟩,
    ⟨fun h => cert (forward h), isBest_of_certificate hv⟩⟩

end JointExpansions.AN13
