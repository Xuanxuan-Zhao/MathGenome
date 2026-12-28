import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.LocalVanishing

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN17.D03_02
open WholeSobolev LocalVanishing
variable {d : ℕ}

private lemma weights {x y z : ℝ} (h : x < y ∧ y < z) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ y = a * x + (1-a) * z := by
  have hz := sub_pos.mpr (h.1.trans h.2)
  refine ⟨(z-y)/(z-x), div_pos (sub_pos.mpr h.2) hz,
    (div_lt_one hz).mpr (by linarith [h.1]), ?_⟩
  field_simp
  ring

private lemma coeff {p s b : ℝ} (hp : 0 < p) (hs : 0 < s) (hb : 0 < b)
    (h : p < s ∧ s < b ∨ b < s ∧ s < p) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (ENNReal.ofReal s)⁻¹ =
      ENNReal.ofReal a / ENNReal.ofReal p + ENNReal.ofReal (1-a) / ENNReal.ofReal b := by
  have hw : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ s⁻¹ = a * p⁻¹ + (1-a) * b⁻¹ := by
    rcases h with h | h
    · obtain ⟨a,ha,ha',he⟩ := weights ⟨(inv_lt_inv₀ hb hs).mpr h.2,
        (inv_lt_inv₀ hs hp).mpr h.1⟩
      exact ⟨1-a, by linarith, by linarith, by linarith⟩
    · exact weights ⟨(inv_lt_inv₀ hp hs).mpr h.2, (inv_lt_inv₀ hs hb).mpr h.1⟩
  obtain ⟨a,ha,ha',he⟩ := hw
  refine ⟨a,ha,ha',?_⟩
  have hf := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := a))
    (ENNReal.ofReal_ne_zero_iff.mpr hp)
  have hg := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := 1-a))
    (ENNReal.ofReal_ne_zero_iff.mpr hb)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr hs)) (ENNReal.add_ne_top.mpr ⟨hf,hg⟩)).mp
  rw [ENNReal.toReal_inv, ENNReal.toReal_add hf hg, ENNReal.toReal_div,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha'.le), div_eq_mul_inv, div_eq_mul_inv]
  exact he

private def Converges (u : ℕ → Space d) (s : ℝ) : Prop :=
  (∀ n, MemLp (scalar d (u n)) (ENNReal.ofReal s) volume) ∧
  Tendsto (fun n => (eLpNorm (scalar d (u n)) (ENNReal.ofReal s) volume).toReal)
    atTop (𝓝 0)

private lemma transfer (hd : 1 ≤ d) (u : ℕ → Space d) {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M)
    {p s b : ℝ} (hp : 0 < p) (hs : 0 < s) (hb : 0 < b)
    (had : admissible d (ENNReal.ofReal b))
    (h : p < s ∧ s < b ∨ b < s ∧ s < p) (hv : Converges u p) :
    Converges u s := by
  obtain ⟨a,ha,ha',he⟩ := coeff hp hs hb h
  have hc := sub_pos.mpr ha'
  obtain ⟨K,hK,hbnd⟩ := embedding d hd _ had
  have hi (n : ℕ) := D11.Ch10.ElementaryNormInterpolation.eLpNorm_interpolation
    volume _ _ _ a (scalar d (u n)) ha ha' he (Lp.stronglyMeasurable _).measurable
  have hf (n : ℕ) := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ha.le (hv.1 n).eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hc.le (hbnd (u n)).1.eLpNorm_ne_top)
  refine ⟨fun n => (hi n).trans_lt (lt_top_iff_ne_top.mpr (hf n)), ?_⟩
  have ht := (hv.2.rpow_const_nhds_zero ha).mul_const ((K*M) ^ (1-a))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => ENNReal.toReal_nonneg) (fun n => ?_)
  have hr := ENNReal.toReal_mono (hf n) (hi n)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
    ((hbnd (u n)).2.trans (mul_le_mul_of_nonneg_left (hu n) hK.le)) hc.le)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))

private lemma upper {s : ℝ} (hs : 2 < s) (hd : 3 ≤ d → s < (critical d).toReal) :
    ∃ b : ℝ, s < b ∧ admissible d (ENNReal.ofReal b) := by
  have aux (b : ℝ) (h : s < b) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal b := by
    simpa using ENNReal.ofReal_le_ofReal (hs.trans h).le
  by_cases h : 3 ≤ d
  · refine ⟨_, hd h, aux _ (hd h), fun _ => ENNReal.ofReal_ne_top, fun _ => ?_⟩
    rw [ENNReal.ofReal_toReal (by simp [critical])]
  · have h' : s < s+1 := by linarith
    exact ⟨_, h', aux _ h', fun _ => ENNReal.ofReal_ne_top, fun hh => (h hh).elim⟩

set_option maxHeartbeats 800000 in
theorem vanishing : Spec.Vanishing := by
  intro d hd
  obtain ⟨C,R,hC,hR,h⟩ := power_bound d hd
  refine ⟨C,R,hC,hR,h,?_⟩
  rintro u ⟨M,hu⟩ hm
  have hp := (q_range hd).2
  have hp' : 0 < s₀ d := by linarith
  have hv : Converges u (s₀ d) := by
    refine ⟨fun n => (h (u n)).1, ?_⟩
    have he : 0 < (s₀ d - 2) / 2 := by linarith
    have ht := ((hm.rpow_const_nhds_zero he).const_mul C).mul_const (M ^ 2)
    rw [mul_zero, zero_mul] at ht
    have hz : Tendsto (fun n =>
        (eLpNorm (scalar d (u n)) (ENNReal.ofReal (s₀ d)) volume).toReal ^ s₀ d)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _) (fun n => ?_)
      have hn : 0 ≤ mass R (u n) :=
        Real.iSup_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
      exact (h (u n)).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hu n) 2)
        (mul_nonneg hC.le (Real.rpow_nonneg hn _)))
    simpa only [Real.rpow_rpow_inv ENNReal.toReal_nonneg hp'.ne'] using
      hz.rpow_const_nhds_zero (inv_pos.mpr hp')
  intro s hs hcrit
  change Converges u s
  have hs' : 0 < s := by linarith
  rcases lt_trichotomy s (s₀ d) with hlt | rfl | hgt
  · have had : admissible d (ENNReal.ofReal 2) := by
      refine ⟨by simp, fun _ => ENNReal.ofReal_ne_top, fun h3 => ?_⟩
      simpa [q, show d ≠ 1 by omega, show d ≠ 2 by omega] using (q_range hd).1.1
    exact transfer hd u hu hp' hs' (by norm_num) had (.inr ⟨hs,hlt⟩) hv
  · exact hv
  · obtain ⟨b,hb,had⟩ := upper hs hcrit
    exact transfer hd u hu hp' hs' (hs'.trans hb) had (.inl ⟨hgt,hb⟩) hv

end FourVolumeAnalysis.AN17.D03_02
