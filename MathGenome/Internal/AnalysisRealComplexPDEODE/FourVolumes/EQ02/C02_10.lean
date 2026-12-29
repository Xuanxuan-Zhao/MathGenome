import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.EulerDefect
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_10

open Set MeasureTheory
namespace FourVolumes.EQ02

theorem eulerUniformError : Specs.eulerUniformErrorType := by
  intro E _ _ _ B f M L s b p x hf he hp hx hc eq hL lip
  letI := FiniteDimensional.complete ℝ E
  let D := eulerDelta B f M p.mesh
  have hD : 0 ≤ D := by
    apply Real.sSup_nonneg
    rintro _ ⟨_, _, _, _, _, _, rfl⟩
    exact norm_nonneg _
  have hz : LipschitzOnWith ⟨M, hf.2.2.1⟩ p.path (Icc s b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht r hr
    rw [dist_eq_norm, Real.dist_eq]
    exact p.euler_lipschitz hf he hp t ht r hr
  let F := fun r => f r (p.path r)
  let G := fun r => f r (x r)
  have hF : ContinuousOn F (Icc s b) :=
    hf.2.1.comp (continuousOn_id.prodMk hz.continuousOn) (fun r hr => hp r hr)
  have hG : ContinuousOn G (Icc s b) :=
    hf.2.1.comp (continuousOn_id.prodMk hc) (fun r hr => hx r hr)
  let u := fun r => ‖p.path r - x r‖
  have hu : ContinuousOn u (Icc s b) := (hz.continuousOn.sub hc).norm
  have bound : ∀ t ∈ Icc s b, u t ≤ (b - s) * D + ∫ r in s..t, L * u r := by
    intro t ht
    have sub : Icc s t ⊆ Icc s b := Icc_subset_Icc le_rfl ht.2
    have iF := (hF.mono sub).intervalIntegrable_of_Icc ht.1 (μ := volume)
    have iG := (hG.mono sub).intervalIntegrable_of_Icc ht.1 (μ := volume)
    have iu : IntervalIntegrable (fun r => L * u r) volume s t :=
      (continuousOn_const.mul (hu.mono sub)).intervalIntegrable_of_Icc ht.1
    have split : p.path t - x t =
        (p.path t - p.path s - ∫ r in s..t, F r) + ∫ r in s..t, F r - G r := by
      rw [eq t ht, intervalIntegral.integral_sub iF iG]
      unfold G
      abel
    unfold u at *
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (p.euler_residual hf he hp t ht).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 s) hD)
    · refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      exact intervalIntegral.integral_mono_on ht.1 (iF.sub iG).norm iu
        (fun r hr => lip r (sub hr) _ _ (hp r (sub hr)) (hx r (sub hr)))
  intro t ht
  obtain ⟨ha, hb⟩ := gronwallAllowanceForward (a := fun _ => (b - s) * D)
    (b := fun _ => L) hu continuousOn_const continuousOn_const.integrableOn_Icc
    (Filter.Eventually.of_forall fun _ => hL) bound t ht
  have h := ha.trans (hb (fun _ _ _ _ _ => le_rfl))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s)] at h
  change u t ≤ (b - s) * Real.exp (L * (b - s)) * D
  rw [mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) hL))
    (mul_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) hD))

theorem eulerClassicalError : Specs.eulerClassicalErrorType := by
  intro E _ _ _ B f M L s b p x hf he hp hx hL lip
  have eq := (ivp_iff_integral hx.1.1 hx.2.1 hx.1.2.1 hx.1.2.2.1 hf.2.1).mp hx
  exact eulerUniformError p hf he hp hx.1.2.1 hx.1.2.2.1 eq hL lip

end FourVolumes.EQ02
