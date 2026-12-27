import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_01
import MathGenome.Internal.FourierSobolev.P102.U4.DifferenceQuotientConverse

open Set TopologicalSpace MeasureTheory P102.U4 P102.U4.DifferenceQuotient
open scoped ENNReal Pointwise

namespace JointAnalysis.AN11

theorem sobolev_acl : Expected.SobolevACL := by
  intro d 𝕜 _ Ω p _ _ u j
  exact (acl_characterization d (Nat.zero_le _ |>.trans_lt j.isLt) 𝕜 Ω j
    (sobolevUnderlying u) (firstWeakDerivative u j)
    (domainLp_locallyIntegrable Ω p _) (domainLp_locallyIntegrable Ω p _)).mp
      (sobolev_derivative_distribution Ω 1 p u (firstSobolevIndex j))

private theorem neighborhood_mono {d : ℕ} {A B : Set (Space d)} (hAB : A ⊆ B) (h : ℝ) :
    neighborhood A h ⊆ neighborhood B h := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hAB hx, y, hy, rfl⟩

theorem sobolev_quotient_estimate : Expected.SobolevQuotientEstimate := by
  intro d 𝕜 _ Ω p hp hpt u j V h hV hh hmargin
  have hN : neighborhood V h ⊆ (Ω : Set (Space d)) :=
    (neighborhood_mono subset_closure h).trans hmargin
  have hv := (Lp.memLp (firstWeakDerivative u j)).mono_measure
    (Measure.restrict_mono hN (le_refl volume))
  obtain ⟨W, hW⟩ := exists_exhaustion V
  have hsub (n : ℕ) : neighborhood (W n : Set (Space d)) h ⊆ neighborhood (V : Set (Space d)) h :=
    neighborhood_mono (subset_closure.trans (hW.2.1 n).2) h
  -- Keep the step fixed while exhausting V.
  have stage (n : ℕ) := difference_quotient_estimate d
    (Nat.zero_le _ |>.trans_lt j.isLt) 𝕜 Ω (W n) j h p hp.out hpt hh
    (hW.2.1 n).1 ((hW.2.1 n).2.trans hV) ((hsub n).trans hN)
    (sobolevUnderlying u) (firstWeakDerivative u j)
    (domainLp_locallyIntegrable Ω p _) (domainLp_locallyIntegrable Ω p _)
    (hv.mono_measure (Measure.restrict_mono (hsub n) (le_refl volume)))
    (sobolev_derivative_distribution Ω 1 p u (firstSobolevIndex j))
  have hm n := (stage n).1.aestronglyMeasurable
  suffices hb : eLpNorm (quotient (sobolevUnderlying u) j h) p
      (volume.restrict (V : Set (Space d))) ≤
      eLpNorm (firstWeakDerivative u j) p (volume.restrict (neighborhood V h)) by
    exact ⟨hb.trans_lt hv.eLpNorm_lt_top, hb⟩
  rw [eLpNorm_exhaustion hW (ne_of_gt (zero_lt_one.trans_le hp.out)) hpt hm]
  exact iSup_le fun n => (stage n).2.trans
    (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub n) (le_refl volume)))

theorem quotient_local_converse : Expected.QuotientLocalConverse :=
  P102.U4.difference_quotient_converse

theorem quotient_global_converse : Expected.QuotientGlobalConverse :=
  P102.U4.difference_quotient_converse_global

end JointAnalysis.AN11
