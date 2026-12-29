import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_LEGENDRE_INTEGRALS
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real Filter Topology Set intervalIntegral
namespace JointExpansions.AN14.Legendre

private def pairing (m : ℝ) :=
  K m * completeE (1-m) - (K m - completeE m) * K (1-m)

private lemma pairing_deriv {m : ℝ} (hm : 0 < m) (h : m < 1) :
    HasDerivAt pairing 0 m := by
  obtain ⟨e,k,_⟩ := identities m hm h
  have hc := sub_pos.mpr h
  obtain ⟨ec,kc,_⟩ := identities (1-m) hc (by linarith)
  have d := (hasDerivAt_id' m).const_sub (1 : ℝ)
  have hd := (k.mul (ec.comp m d)).sub ((k.sub e).mul (kc.comp m d))
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.sub_apply, sub_sub_cancel]
  field_simp
  ring

private lemma bounds {m : ℝ} (hm : 0 < m) (h : m < 1) :
    0 ≤ K m ∧ completeE m ≤ K m ∧ (1-m)*K m ≤ completeE m ∧
    √(1-m)*K m ≤ π/2 := by
  obtain ⟨hp,hi,he,_⟩ := regular (π/2) m 0 hm h zero_lt_one
  have low (t : ℝ) : 1-m ≤ 1-m*sin t^2 := by
    nlinarith [mul_nonneg hm.le (show 0 ≤ 1 - sin t^2 by
      linarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)])]
  have sq (t : ℝ) : weight m t ^ 2 = 1-m*sin t^2 :=
    Real.sq_sqrt ((sub_nonneg.mpr h.le).trans (low t))
  unfold K F completeE E
  refine ⟨integral_nonneg_of_forall pi_div_two_pos.le
    (fun t => div_nonneg zero_le_one (hp t).le), ?_, ?_, ?_⟩
  · apply integral_mono pi_div_two_pos.le he hi
    intro t
    apply (le_div_iff₀ (hp t)).2
    nlinarith [sq t, mul_nonneg hm.le (sq_nonneg (sin t))]
  · rw [← integral_const_mul]
    apply integral_mono pi_div_two_pos.le (hi.const_mul _) he
    intro t
    dsimp only
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (hp t)]
    nlinarith [sq t, low t]
  · rw [← integral_const_mul]
    calc
      _ ≤ ∫ _t in (0:ℝ)..π/2, (1:ℝ) := by
        apply integral_mono pi_div_two_pos.le (hi.const_mul _) intervalIntegrable_const
        intro t
        dsimp only
        rw [← mul_div_assoc, mul_one, div_le_iff₀ (hp t), one_mul]
        exact Real.sqrt_le_sqrt (low t)
      _ = π/2 := by simp

private lemma error_bound {m : ℝ} (hm : 0 < m) (h : m < 1) :
    0 ≤ (K m - completeE m) * K (1-m) ∧
    (K m - completeE m) * K (1-m) ≤ √m * K m * (π/2) := by
  obtain ⟨hk,he,hl,_⟩ := bounds hm h
  obtain ⟨hc,_,_,hb⟩ := bounds (sub_pos.mpr h) (show 1-m < 1 by linarith)
  rw [sub_sub_cancel] at hb
  refine ⟨mul_nonneg (sub_nonneg.mpr he) hc, ?_⟩
  calc
    _ ≤ m * K m * K (1-m) := mul_le_mul_of_nonneg_right (by linarith) hc
    _ = √m * K m * (√m * K (1-m)) := by
      linear_combination -K m * K (1-m) * Real.sq_sqrt hm.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.sqrt_nonneg _) hk)

private lemma small : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx h using ⟨hx,h⟩

private lemma pairing_limit : Tendsto pairing (𝓝[>] 0) (𝓝 (π/2)) := by
  obtain ⟨_,_,_,hk,_,he,_⟩ := endpoints
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hi.const_sub 1, ?_⟩
    filter_upwards [small] with x hx using sub_lt_self _ hx.1
  have hu := ((hi.sqrt.mul hk).mul_const (π/2))
  simp only [Real.sqrt_zero, zero_mul] at hu
  have herr : Tendsto (fun m => (K m - completeE m) * K (1-m)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (small.mono fun _ h => (error_bound h.1 h.2).1)
      (small.mono fun _ h => (error_bound h.1 h.2).2)
  unfold pairing
  simpa only [mul_one, sub_zero, Function.comp_def] using
    (hk.mul (he.comp hc)).sub herr

/-- Legendre's relation in the real parameter m = k². -/
theorem complementaryRelation (m : ℝ) (hm : 0 < m) (h : m < 1) :
    K m * completeE (1-m) + completeE m * K (1-m) - K m * K (1-m) = π / 2 := by
  have eq : pairing =ᶠ[𝓝[>] 0] fun _ => pairing m := by
    filter_upwards [small] with x hx
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
      (f := pairing) (fun y hy => (pairing_deriv hy.1 hy.2).differentiableAt.differentiableWithinAt)
      (fun _ hy => (pairing_deriv hy.1 hy.2).deriv) hx ⟨hm,h⟩
  have val : pairing m = π/2 := tendsto_nhds_unique tendsto_const_nhds (pairing_limit.congr' eq)
  rw [← val]
  unfold pairing
  ring

end JointExpansions.AN14.Legendre
