import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem seriesComparison :
  ∀ (b c : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    SequenceEventually (fun n => 0 ≤ b n) →
    SequenceEventually (fun n => 0 ≤ c n) →
    SequenceEventually (fun n => b n ≤ C * c n) →
    RealSeriesConverges c → RealSeriesConverges b := by
  intro b c C _ hb hc hbc h
  exact real_series_comparison b c C hb hc hbc h

theorem pSeriesIff :
  ∀ p : ℝ, RealSeriesConverges (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) ↔ 1 < p := by
  intro p
  have heq : (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) =
      (fun n : ℕ => realPower ((n : ℝ) + 1) (-p)) := by
    funext n
    exact (realPower_eq_rpow _ (by positivity) _).symm
  rw [heq]
  exact p_series_converges_iff p

theorem positiveIndexRoot :
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
    nonnegativeRoot (n+1) x = x ^ (1 / (↑(n+1 : ℕ) : ℝ)) := by
  intro n x hx
  rw [one_div]
  exact (nonnegativeRoot_unique _ (Nat.succ_pos n) x hx _
    (Real.rpow_nonneg hx _) (Real.rpow_inv_natCast_pow hx (Nat.succ_ne_zero n))).symm

private theorem limits_nonneg (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) :
    0 ≤ sequenceLiminf b ∧ 0 ≤ sequenceLimsup b := by
  constructor
  · exact le_iSup_of_le 0 (le_iInf fun n => le_iInf fun _ => EReal.coe_le_coe (hb n))
  · exact le_iInf fun N =>
      le_iSup_of_le N (le_iSup_of_le le_rfl (EReal.coe_le_coe (hb N)))

private theorem realRoot_eq (a : ℕ → ℝ) :
    realSeriesRootLimsup a =
      sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) := by
  unfold realSeriesRootLimsup
  apply congrArg sequenceLimsup
  funext n
  rw [Real.norm_eq_abs]
  exact positiveIndexRoot n _ (abs_nonneg _)

private theorem complexRoot_eq (a : ℕ → ℂ) :
    complexSeriesRootLimsup a =
      sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) := by
  unfold complexSeriesRootLimsup
  apply congrArg sequenceLimsup
  funext n
  exact positiveIndexRoot n _ (norm_nonneg _)

theorem realTestLimitsNonneg :
  ∀ a : ℕ → ℝ,
    0 ≤ sequenceLiminf (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) := by
  intro a
  have h := limits_nonneg (fun n => ‖a (n+1) / a n‖) (fun _ => norm_nonneg _)
  rw [← realRoot_eq]
  exact ⟨h.1, h.2, real_root_limsup_nonneg a⟩

theorem realRatioAbsolute :
  ∀ a : ℕ → ℝ, SequenceEventually (fun n => a n ≠ 0) →
    sequenceLimsup (fun n => ‖a (n+1) / a n‖) < 1 →
    RealSeriesAbsolutelyConverges a := by
  intro a ha h
  simp only [Real.norm_eq_abs] at h
  exact (real_ratio_test a ha h).1

theorem realRatioDiverges :
  ∀ a : ℕ → ℝ, SequenceEventually (fun n => a n ≠ 0) →
    1 < sequenceLiminf (fun n => ‖a (n+1) / a n‖) →
    ¬ RealSeriesConverges a := by
  intro a ha h
  simp only [Real.norm_eq_abs] at h
  exact real_liminf_ratio_divergence a ha h

theorem realRootAbsolute :
  ∀ a : ℕ → ℝ,
    sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) < 1 →
    RealSeriesAbsolutelyConverges a := by
  intro a h
  rw [← realRoot_eq] at h
  exact real_root_test_absolute a h

theorem realRootDiverges :
  ∀ a : ℕ → ℝ,
    1 < sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) →
    ¬ RealSeriesConverges a := by
  intro a h
  rw [← realRoot_eq] at h
  exact real_root_test_diverges a h

theorem complexTestLimitsNonneg :
  ∀ a : ℕ → ℂ,
    0 ≤ sequenceLiminf (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1) / a n‖) ∧
    0 ≤ sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) := by
  intro a
  have h := limits_nonneg (fun n => ‖a (n+1) / a n‖) (fun _ => norm_nonneg _)
  rw [← complexRoot_eq]
  exact ⟨h.1, h.2, complex_root_limsup_nonneg a⟩

theorem complexRatioAbsolute :
  ∀ a : ℕ → ℂ, SequenceEventually (fun n => a n ≠ 0) →
    sequenceLimsup (fun n => ‖a (n+1) / a n‖) < 1 →
    ComplexSeriesAbsolutelyConverges a := by
  intro a ha h
  exact (complex_ratio_test a ha h).1

theorem complexRatioDiverges :
  ∀ a : ℕ → ℂ, SequenceEventually (fun n => a n ≠ 0) →
    1 < sequenceLiminf (fun n => ‖a (n+1) / a n‖) →
    ¬ ComplexSeriesConverges a := by
  intro a ha h
  exact complex_liminf_ratio_divergence a ha h

theorem complexRootAbsolute :
  ∀ a : ℕ → ℂ,
    sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) < 1 →
    ComplexSeriesAbsolutelyConverges a := by
  intro a h
  rw [← complexRoot_eq] at h
  exact complex_root_test_absolute a h

theorem complexRootDiverges :
  ∀ a : ℕ → ℂ,
    1 < sequenceLimsup (fun n => ‖a (n+1)‖ ^ (1 / (↑(n+1 : ℕ) : ℝ))) →
    ¬ ComplexSeriesConverges a := by
  intro a h
  rw [← complexRoot_eq] at h
  exact complex_root_test_diverges a h

end FourVolumes.AN01
