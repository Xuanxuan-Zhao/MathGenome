import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Concentration
import MathGenome.Internal.NotesSupplements057.NotesR057.P102.U121.Embedding
import MathGenome.Internal.FourierSobolev.P102.Sobolev.TrudingerMoser

/-! R057-P1-02-121. Complex Moser profiles and simultaneous concentration. -/
open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Sobolev
open P102.Sobolev.TrudingerMoser P102.Sobolev.MoserMembership
open scoped ENNReal Topology
namespace NotesR057.P102.U121

set_option maxHeartbeats 800000

theorem complexProfile : ComplexProfileStatement := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω c R hR hsub L hL f μ
  obtain ⟨u, hu, hg⟩ := moser_profiles_membership d hd Ω c R hR hsub L hL
  obtain ⟨J, hJ⟩ := embedding d hd Ω
  obtain ⟨hc, hgrad, hsize, he⟩ := hJ u
  have hcont := continuous_moserFunction hd c hR hL
  refine ⟨J u, ?_, Complex.continuous_ofReal.comp hcont, ?_, ?_, ?_,
    moser_core_volume (by omega : 0 < d) c R L, ?_, ?_, ?_⟩
  · filter_upwards [hc (zeroSobolevIndex d 1), hu] with x hx hux
    exact hx.trans (congrArg Complex.ofReal hux)
  · intro x hx
    exact congrArg Complex.ofReal (moserFunction_core hd c hR hL hx)
  · intro x hx
    simp only [f, profile_zero_outside c hR hL hx, Complex.ofReal_zero]
  · intro x hlo hhi
    have hn : 0 < ‖x - c‖ := lt_of_lt_of_le (mul_pos hR (Real.exp_pos _)) hlo
    apply congrArg Complex.ofReal
    rw [profile_eq_clipped_log hd c hR hL x, min_eq_right hhi,
      max_eq_right (show logarithmicRadius d R L ≤ ‖x - c‖ from hlo),
      Real.log_div hR.ne' hn.ne']
    ring
  · exact (eLpNorm_congr_norm_ae (weakGradient_aestronglyMeasurable Ω d (J u).val)
      (weakGradient_aestronglyMeasurable Ω d u.val) hgrad).trans hg
  · rw [hsize, eLpNorm_congr_ae hu]
    refine le_antisymm ?_ (moserHeight_le_eLpNorm_top hd Ω c hR hL hsub)
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (moserFunction_nonneg hd c R hL x)]
    exact moserFunction_le_height hd c R hL x
  · intro α
    rw [he]
    refine (moser_exponential_lower hd Ω c hR hL hsub α).trans_eq ?_
    apply lintegral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]

theorem concentration : ConcentrationStatement := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω hne hb
  obtain ⟨c, R, u, hR, hsub, hrep, hfinite, htop, hexp⟩ :=
    trudinger_moser_concentration d hd Ω hne hb
  obtain ⟨J, hJ⟩ := embedding d hd Ω
  refine ⟨c, R, fun n => J (u n), hR, hsub, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hcont, hu, hg⟩ := hrep n
    obtain ⟨hc, hgrad, _⟩ := hJ (u n)
    refine ⟨Complex.continuous_ofReal.comp hcont, ?_, ?_⟩
    · filter_upwards [hc (zeroSobolevIndex d 1), hu] with x hx hux
      exact hx.trans (congrArg Complex.ofReal hux)
    · exact (eLpNorm_congr_norm_ae (weakGradient_aestronglyMeasurable Ω d (J (u n)).val)
        (weakGradient_aestronglyMeasurable Ω d (u n).val) hgrad).trans hg
  · intro r hr hrfin
    obtain ⟨B, hB, hbound⟩ := hfinite r hr hrfin
    refine ⟨B, hB, fun n => ?_⟩
    have h := ((hJ (u n)).2.2.1 r).trans_le (hbound n).2
    exact ⟨h.trans_lt hB, h⟩
  · exact htop.congr fun n => ((hJ (u n)).2.2.1 ⊤).symm
  · intro α hα
    exact (hexp α hα).congr fun n => ((hJ (u n)).2.2.2 α).symm

end NotesR057.P102.U121
