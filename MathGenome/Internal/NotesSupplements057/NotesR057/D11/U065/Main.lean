import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U065.Main

open MeasureTheory D11.Ch06.AbsoluteSeries D11.Ch06.ScalarIntegral
open D11.Ch05.NonnegativeIntegral D11.Ch04.AeCommonException
open scoped ENNReal

/-- R057-D11-065. Absolute integral error bounded by the integrated tail. -/
theorem NotesR057.D11.U065.absoluteSeriesTail :
    Specs.NotesR057.D11.U065.absoluteSeriesTail := by
  intro X 𝕜 _ _ _ _ μ F hm hfin N
  have h : (∑' n, nonnegativeIntegral μ (fun x => ENNReal.ofReal ‖F n x‖)) < ∞ := by
    simpa only [integral_eq_lintegral, ofReal_norm] using hfin
  obtain ⟨ha, _, _, _, _, herr, _⟩ := absolute_series_interchange μ F hm h
  constructor
  · simp_rw [norm_sub_rev (absoluteSeriesSum F _)]
    exact herr N
  · have hae : ∀ᵐ x ∂μ, Summable (fun n => ‖F n x‖) :=
      (almostEverywhere_iff_native μ _).mp ha
    rw [← lintegral_tsum (fun j => (hm (N + j)).enorm.aemeasurable)]
    apply lintegral_mono_ae
    filter_upwards [hae] with x hx
    have he : absoluteSeriesSum F x - ∑ n ∈ Finset.range N, F n x =
        ∑' j, F (N + j) x := by
      rw [sub_eq_iff_eq_add', absoluteSeriesSum, if_pos hx]
      simp_rw [Nat.add_comm N]
      exact (hx.of_norm.sum_add_tsum_nat_add N).symm
    rw [he]
    exact enorm_tsum_le_tsum_enorm
