import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_LAPLACE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LaplaceLocalize
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Metric Filter Topology Set MeasureTheory Laplacian
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace JointExpansions.AN15.Laplace

private lemma tailBound (p k t M : ℝ) (hk : 0 < k) (N : ℕ) :
    ∀ᶠ l : ℝ in atTop,
      ((2 * Real.pi / l) ^ p)⁻¹ * (Real.exp (-k * (l-t)) * M) ≤ 1 / l ^ N := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + N) k hk).mul_const
    (Real.exp (k*t) * M / (2 * Real.pi)^p)
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop (0 : ℝ)]
    with l hl hpos
  apply (le_div_iff₀ (pow_pos hpos N)).mpr
  refine le_trans (le_of_eq ?_) hl.le
  rw [Real.rpow_add hpos, Real.rpow_natCast, Real.div_rpow (by positivity) hpos.le,
    inv_div, show -k * (l-t) = -k*l + k*t by ring, Real.exp_add]
  ring

private lemma sameCoefficients {d : ℕ} {b B : Space d → ℂ}
    (h : B =ᶠ[𝓝 0] b) (j : ℕ) :
    (laplacian^[j] B) 0 = (laplacian^[j] b) 0 := by
  suffices laplacian^[j] B =ᶠ[𝓝 0] laplacian^[j] b from this.eq_of_nhds
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact InnerProductSpace.laplacian_congr_nhds ih

private lemma combine {q s C D : ℝ} (hs : 0 < s) (hD : 0 < D)
    {I G P r : ℂ} (hg : G = s • (P + r)) (hr : ‖r‖ ≤ C / D)
    (he : s⁻¹ * ‖Real.exp q • I - G‖ ≤ 1 / D) :
    ∃ e : ℂ, ‖e‖ ≤ (|C| + 1) / D ∧ I = Real.exp (-q) • (s • (P + e)) := by
  refine ⟨r + s⁻¹ • (Real.exp q • I - G), ?_, ?_⟩
  · rw [add_div]
    refine (norm_add_le _ _).trans (add_le_add (hr.trans
      (div_le_div_of_nonneg_right (le_abs_self C) hD.le)) ?_)
    rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  · rw [← add_assoc, smul_add, smul_inv_smul₀ hs.ne', ← hg, add_sub_cancel,
      Real.exp_neg, inv_smul_smul₀ (Real.exp_pos q).ne']

theorem expansion : ExpectedExpansion := by
  intro d I E S φ a c H r t M hr ht f g w data gap bounds
  obtain ⟨R,hR,δ,hδ,k,hk,Y,X,L,χ,b,hχ,sχ,one,jets,info⟩ :=
    localizeLebesgue (d := d) I S φ a c H r t M hr ht data gap bounds
  refine ⟨R,hR,δ,hδ,Y,X,L,χ,b,hχ,sχ,one,jets,?_,?_⟩
  · intro i
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃,_⟩ := info i
    exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃⟩
  intro N hN
  choose A hA using jets
  let D := ∑ n ∈ Finset.range (2*N+1), |A n|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨C,hC⟩ := (gaussianTaylor d N hN).2 D hD
  refine ⟨|C|+1, by positivity, ?_⟩
  filter_upwards [tailBound ((d : ℝ)/2) k t M hk N, eventually_ge_atTop t] with l hl hlt
  intro i
  obtain ⟨_,_,_,_,_,_,_,_,smooth,compact,_,defb,valb,_,tail⟩ := info i
  have hpos := ht.trans_le hlt
  have bd : ∀ n ≤ 2*N, ∀ x, ‖iteratedFDeriv ℝ n (b i) x‖ ≤ D := by
    intro n hn x
    refine (hA n i x (mem_univ _)).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  obtain ⟨z,hz,hG⟩ := hC (b i) smooth compact bd l hpos
  have htail := tail l hlt
  have heq : ∀ u : E, -l * (‖u‖^2/2) = -(l/2) * ‖u‖^2 := by intro u; ring
  simp only [heq] at htail
  have hs : 0 < (2 * Real.pi / l) ^ ((d : ℝ)/2) := by positivity
  obtain ⟨e,he,hI⟩ := combine hs (pow_pos hpos N) hG hz
    ((mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hs.le)).trans hl)
  refine ⟨e,he,?_⟩
  intro ψ hψ B
  have eq : B =ᶠ[𝓝 0] b i := by
    filter_upwards [hψ,ball_mem_nhds (0 : E) hδ] with u hu hur
    simp only [B,defb,one u hur,hu]
  refine ⟨eq.eq_of_nhds.trans valb,?_⟩
  simpa only [sameCoefficients eq, neg_mul] using hI

end JointExpansions.AN15.Laplace
