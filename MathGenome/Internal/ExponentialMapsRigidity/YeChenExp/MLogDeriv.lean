import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLogDeriv
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenExp

open private real_deriv_log_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
open private partition_displacement_le path_extend_mem holomorphic_contDiffOn_real
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem ne_zero_of_omits_zero {U : Set ℂ} {g : ℂ → ℂ}
    (hg : 0 ∉ g '' U) {z : ℂ} (hz : z ∈ U) : g z ≠ 0 :=
  fun h => hg ⟨z, hz, h⟩

theorem logDeriv_bound : Specs.YeChenExp.MLogDeriv.logDeriv_bound_type := by
  intro U g z hs hp hg ho hz
  have hR := isRiemannComponent_of_domain hg.1.1 hs hp hz
  let ψ := (normalizedRiemannPair U z).1
  have hψ := normalized_riemann_pair hR
  have hψ0 : ψ 0 = z := hψ.2.2.1
  have hmaps : MapsTo ψ unitDisk U :=
    hψ.2.1.2.2.1.mono_right (connectedComponentIn_subset U z)
  have hψhol : D12Complex.HolomorphicOn unitDisk ψ := hψ.2.1.1
  have hψinj : InjOn ψ unitDisk := hψ.2.1.2.2.2.2.1.injOn
  have hcomp : UnivalentOn unitDisk (g ∘ ψ) :=
    ⟨⟨hψhol.1, fun w hw => (hg.1.2 _ (hmaps hw)).comp w (hψhol.2 w hw)⟩,
      hg.2.comp hψinj hmaps⟩
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hquarter := quarter (g ∘ ψ) 0 1 zero_lt_one hcomp
  have homit : (0 : ℂ) ∉ disk ((g ∘ ψ) 0) (1 * ‖deriv (g ∘ ψ) 0‖ / 4) := by
    intro h
    obtain ⟨w, hw, he⟩ := hquarter h
    exact ho ⟨ψ w, hmaps hw, he⟩
  change ¬ dist (0 : ℂ) ((g ∘ ψ) 0) < 1 * ‖deriv (g ∘ ψ) 0‖ / 4 at homit
  have hsize := le_of_not_gt homit
  rw [dist_comm, dist_zero_right, deriv_comp 0 (hg.1.2 _ (hmaps hzero))
    (hψhol.2 _ hzero), norm_mul, one_mul] at hsize
  change ‖deriv g (ψ 0)‖ * conformalRadius U z / 4 ≤ ‖g (ψ 0)‖ at hsize
  rw [hψ0] at hsize
  have hcr := conformalRadius_pos hR
  have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (ne_zero_of_omits_zero ho hz)
  refine ⟨?_, ?_⟩
  · rw [norm_div, div_le_div_iff₀ hgz hcr]
    linarith
  · rw [(coveringRadius_eq_conformalRadius hR).2]
    ring

theorem logModulus_path_bound : Specs.YeChenExp.MLogDeriv.logModulus_path_bound_type := by
  intro U g x y γ hs hp hg ho hγ hc
  have hmem (t : ℝ) : γ.extend t ∈ U := path_extend_mem hγ t
  let F (t : ℝ) := Real.log ‖g (γ.extend t)‖
  let B (t : ℝ) := ENNReal.ofReal
    (hyperbolicDensity U (γ.extend t) * ‖deriv γ.extend t‖)
  obtain ⟨n, ts, hts, h0, h1, hpieces⟩ := hc
  have hsmooth : ContDiffOn ℝ 1 (fun w => Real.log ‖g w‖) U := by
    intro w hw
    have hn := ne_zero_of_omits_zero ho hw
    have hnorm := (contDiffAt_norm ℝ hn : ContDiffAt ℝ 1 norm (g w))
    have hlog := (Real.contDiffAt_log (n := 1)).mpr (norm_ne_zero_iff.mpr hn)
    exact hlog.comp_contDiffWithinAt w
      (hnorm.comp_contDiffWithinAt w (holomorphic_contDiffOn_real hg.1 w hw))
  have hF (i : Fin n) : ContDiffOn ℝ 1 F (Icc (ts i.castSucc) (ts i.succ)) :=
    hsmooth.comp (hpieces i) (fun t _ => hmem t)
  have hspeed (i : Fin n) (t : ℝ) (ht : t ∈ Ioo (ts i.castSucc) (ts i.succ)) :
      ‖deriv F t‖ₑ ≤ 2 * B t := by
    have hdiff := ((hpieces i).differentiableOn (by norm_num) t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hdg := (hg.1.2 _ (hmem t)).hasDerivAt
    have hcomp := (hdg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hdiff.hasDerivAt
    have hdF := real_deriv_log_norm hcomp (ne_zero_of_omits_zero ho (hmem t))
    have hbound := logDeriv_bound hs hp hg ho (hmem t)
    have hderiv : deriv F t =
        ((deriv g (γ.extend t) * deriv γ.extend t) / g (γ.extend t)).re := by
      simpa [F, mul_comm] using hdF.deriv
    dsimp only [B]
    rw [← ofReal_norm, hderiv, Real.norm_eq_abs, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖(deriv g (γ.extend t) * deriv γ.extend t) / g (γ.extend t)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖deriv g (γ.extend t) / g (γ.extend t)‖ * ‖deriv γ.extend t‖ := by
        rw [mul_div_right_comm, norm_mul]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound.1.trans_eq hbound.2) (norm_nonneg _)
  have hforward := partition_displacement_le hts hF hspeed
  have hreverse := partition_displacement_le hts (fun i => (hF i).neg)
    (fun i t ht => by
      have he : deriv (fun s => -F s) t = -deriv F t := deriv.fun_neg
      simpa only [he, enorm_neg] using hspeed i t ht)
  rw [h0, h1] at hforward hreverse
  change _ ≤ 2 * ∫⁻ t in Icc (0 : ℝ) 1, B t
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  by_cases h : Real.log ‖g x‖ ≤ Real.log ‖g y‖
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [F, γ.extend_zero, γ.extend_one] using hforward
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    simpa only [F, γ.extend_zero, γ.extend_one, neg_sub, neg_sub_neg] using hreverse

theorem modulusRatio_path_bounds : Specs.YeChenExp.MLogDeriv.modulusRatio_path_bounds_type := by
  intro U g x y γ L hs hp hg ho hγ hc hL hlen
  have hx := norm_pos_iff.mpr (ne_zero_of_omits_zero ho (hγ ⟨0, γ.source⟩))
  have hy := norm_pos_iff.mpr (ne_zero_of_omits_zero ho (hγ ⟨1, γ.target⟩))
  have h := (logModulus_path_bound γ hs hp hg ho hγ hc).trans (mul_le_mul_right hlen 2)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  have hlog := abs_le.mp ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hL)).mp h)
  rw [← Real.log_div hy.ne' hx.ne'] at hlog
  have he := Real.exp_log (div_pos hy hx)
  constructor
  · rw [← he, Real.exp_le_exp]
    linarith [hlog.1]
  · rw [← he, Real.exp_le_exp]
    exact hlog.2

theorem modulusRatio_uniform : Specs.YeChenExp.MLogDeriv.modulusRatio_uniform_type := by
  intro ε hε
  obtain ⟨η, hη, hExp⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := 0)) ε hε
  let δ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro U g x y γ hs hp hg ho hγ hc hlen
  have hlo := hExp (show dist (-2 * δ) 0 < η by
    rw [Real.dist_eq, sub_zero, abs_of_nonpos (by linarith)]
    dsimp [δ]
    linarith)
  have hhi := hExp (show dist (2 * δ) 0 < η by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    dsimp [δ]
    linarith)
  rw [Real.dist_eq, Real.exp_zero] at hlo hhi
  obtain ⟨hlo', hhi'⟩ := modulusRatio_path_bounds γ hs hp hg ho hγ hc hδ.le hlen
  apply abs_lt.mpr
  constructor
  · linarith [(abs_lt.mp hlo).1]
  · linarith [(abs_lt.mp hhi).2]

end YeChenExp
