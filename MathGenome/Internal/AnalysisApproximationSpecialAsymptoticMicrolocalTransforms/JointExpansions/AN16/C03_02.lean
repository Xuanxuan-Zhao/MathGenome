import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.EndpointDecay

open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace JointExpansions.AN16

private theorem halfLineParts {f g k d : ℝ → ℂ} (h : InitialDerivative f g)
    (hk : ContDiff ℝ 1 k) (hd : ∀ x, HasDerivAt k (d x) x)
    (hf : Integrable (fun t => k t * f t) halfLine)
    (hg : Integrable (fun t => k t * g t) halfLine)
    (hi : Integrable (fun t => d t * f t) halfLine) :
    (∫ t, k t * g t ∂halfLine) + (∫ t, d t * f t ∂halfLine) = 0 - k 0 * f 0 := by
  let u := fun t => k t * f t
  have hac (R : ℝ) (hR : 0 ≤ R) : AbsolutelyContinuousOnInterval u 0 R :=
    hk.contDiffOn.absolutelyContinuousOnInterval.smul (h.1 R hR)
  have he : (fun t => k t * g t + d t * f t) =ᵐ[halfLine] deriv u := by
    filter_upwards [h.2] with x hx
    exact (add_comm _ _).trans ((hd x).mul hx).deriv.symm
  have hu : IntegrableOn (deriv u) (Ioi 0) := (hg.add hi).congr he
  have lim : Tendsto u atTop (𝓝 0) := by
    refine endpointDecayAtTop (a := 0) ?_ hf hu
    intro b x hb hx
    apply (hac x (hb.le.trans hx)).mono
    rw [uIcc_of_le hx, uIcc_of_le (hb.le.trans hx)]
    exact Icc_subset_Icc hb.le le_rfl
  rw [← integral_add hg hi, integral_congr_ae he]
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hu tendsto_id)
  apply (lim.sub_const (u 0)).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (complexFTC (hac R hR)).2.2.symm

theorem laplaceDerivative : Expected.laplaceDerivative := by
  intro f g s h hf hg
  let k := fun t : ℝ => Complex.exp (-s * t)
  have hk : ContDiff ℝ 1 k :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hd (x : ℝ) : HasDerivAt k (-s * k x) x := by
    simpa [k, mul_comm] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-s)).cexp
  have hfi := absoluteLaplace f s hf
  have hi : Integrable (fun t => -s * k t * f t) halfLine := by
    simp_rw [mul_assoc]
    exact hfi.const_mul (-s)
  have e := halfLineParts h hk hd hfi (absoluteLaplace g s hg) hi
  simp only [k, mul_assoc, integral_const_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul] at e
  unfold laplace
  linear_combination e

theorem laplaceHigherDerivative : Expected.laplaceHigherDerivative := by
  intro m F s h hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [laplaceDerivative _ _ s (h m (by omega)) (hm m (by omega)) (hm _ le_rfl),
      ih (fun j hj => h j (by omega)) (fun j hj => hm j (by omega)),
      Finset.sum_range_succ, pow_succ, mul_sub, Finset.mul_sum]
    have eq : (∑ j ∈ Finset.range m, s * (s^(m-1-j) * F j 0)) =
        ∑ j ∈ Finset.range m, s^(m+1-1-j) * F j 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show m+1-1-j = (m-1-j)+1 by omega, pow_succ]
      ring
    rw [eq]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring

private theorem compactMulIntegrable {k f : ℝ → ℂ} (hk : Continuous k)
    (hs : HasCompactSupport k)
    (hf : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable f volume 0 R) :
    Integrable (fun t => k t * f t) halfLine := by
  obtain ⟨R, hR⟩ := hs.isCompact.bddAbove
  have hp := le_max_left (0 : ℝ) R
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
    ((hf _ hp).continuousOn_mul hk.continuousOn)
  apply IntegrableOn.of_inter_support measurableSet_Ioi
  apply hi.mono_set
  intro x hx
  exact ⟨hx.1, (hR (subset_tsupport k (Function.support_mul_subset_left k f hx.2))).trans
    (le_max_right _ _)⟩

theorem zeroExtensionDerivative : Expected.zeroExtensionDerivative := by
  intro f g h φ hφ hs
  have hf (R : ℝ) (hR : 0 ≤ R) : IntervalIntegrable f volume 0 R :=
    (h.1 R hR).continuousOn.intervalIntegrable
  have hg (R : ℝ) (hR : 0 ≤ R) : IntervalIntegrable g volume 0 R := by
    apply (complexFTC (h.1 R hR)).1.congr_ae
    rw [uIoc_of_le hR]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h.2]
      with x hx
    exact hx.deriv
  have hc : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hi := compactMulIntegrable hc.continuous hs hg
  have hj := compactMulIntegrable (hc.continuous_deriv le_rfl) hs.deriv hf
  have e := halfLineParts h hc (fun x => (hc.differentiable one_ne_zero x).hasDerivAt)
    (compactMulIntegrable hc.continuous hs hf) hi hj
  simp_rw [mul_comm (f _) (deriv φ _), mul_comm (g _) (φ _)]
  refine ⟨hj, hi, ?_⟩
  linear_combination -e

end JointExpansions.AN16
