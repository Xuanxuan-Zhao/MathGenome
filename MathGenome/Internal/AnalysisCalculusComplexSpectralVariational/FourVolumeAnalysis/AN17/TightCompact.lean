import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.TightCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CubeCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WholeSobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MassEnergy

noncomputable section
open MeasureTheory Filter TopologicalSpace VariationalNotes.Sobolev
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
open WholeSobolev CubePoincare

private theorem smallTail {d : ℕ} {E : Type} [NormedAddCommGroup E]
    {f : Domain d → E} (hf : MemLp f 2 volume) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, eLpNorm f 2 (volume.restrict (Metric.ball 0 R)ᶜ) < ε := by
  let s (n : ℕ) : Set (Domain d) := (Metric.ball 0 (n : ℝ))ᶜ
  let ν := volume.withDensity (fun x => ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal)
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_ball.compl
  have hm : Antitone s := fun _ _ h =>
    Set.compl_subset_compl.mpr (Metric.ball_subset_ball (Nat.cast_le.mpr h))
  have hfin : ν Set.univ < ∞ := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num) hf.aestronglyMeasurable).mp hf
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hs n).nullMeasurableSet)
    hm ⟨0, (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hfin).ne⟩
  have he : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Domain d))
    exact Set.mem_iInter.mp hx n (Metric.mem_ball.mpr hn)
  rw [he, measure_empty] at ht
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds
    (show 0 < ε ^ (2 : ℝ≥0∞).toReal by positivity))).exists
  refine ⟨n, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable.restrict, one_div, ENNReal.rpow_inv_lt_iff hp]
  change ν (s n) < _ at hn
  unfold ν at hn
  rw [withDensity_apply _ (hs n)] at hn
  exact hn

private theorem splitNorm {d : ℕ} {E : Type} [NormedAddCommGroup E]
    (f : Domain d → E) {s : Set (Domain d)} (hs : MeasurableSet s) :
    eLpNorm f 2 volume ≤ eLpNorm f 2 (volume.restrict s) +
      eLpNorm f 2 (volume.restrict sᶜ) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hs.compl.nullMeasurableSet]
  have he : s.indicator f + sᶜ.indicator f = f := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [he] using
    (eLpNorm_add_le (μ := volume) (f := s.indicator f) (g := sᶜ.indicator f)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private theorem subcritical {d : ℕ} [NeZero d] {p : ℝ}
    (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) :
    admissible d (ENNReal.ofReal p) ∧ theta d (ENNReal.ofReal p) < 1 := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hp0 : 0 < p := by linarith [hp.1]
  have ht : theta d (ENNReal.ofReal p) < 1 := by
    rw [theta, ENNReal.toReal_ofReal hp0.le]
    have h := (lt_div_iff₀ hd).mp (show p - 2 < 4 / d by linarith [hp.2])
    field_simp
    nlinarith [hp.1]
  refine ⟨⟨?_, fun _ => ENNReal.ofReal_ne_top, fun h => ?_⟩, ht⟩
  · simpa using ENNReal.ofReal_le_ofReal hp.1.le
  by_contra! hlt
  have hle := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hlt.le
  have hc : 0 < (critical d).toReal := by
    by_contra! hz
    have he := le_antisymm hz ENNReal.toReal_nonneg
    have hx := theta_critical h
    rw [theta, he, inv_zero] at hx
    have hh : (3 : ℝ) ≤ d := by exact_mod_cast h
    linarith
  apply ht.not_ge
  rw [← theta_critical h]
  have hi := one_div_le_one_div_of_le hc hle
  simp only [one_div] at hi
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hi _) hd.le

private theorem twoEq : Exponent.two.ennreal = 2 := by
  norm_num [Exponent.two, Exponent.ennreal]

set_option maxHeartbeats 800000 in
private theorem strongValue {d : ℕ} (a : ℕ → Space d) (u : Space d)
    (hw : Tendsto (fun j => toWeakSpace ℝ _ (a j)) atTop (𝓝 (toWeakSpace ℝ _ u)))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop,
      eLpNorm (value ⊤ 1 Exponent.two (a j)) 2
        (volume.restrict (Metric.ball 0 R)ᶜ) < ε) :
    Tendsto (fun j => value ⊤ 1 Exponent.two (a j)) atTop
        (𝓝 (value ⊤ 1 Exponent.two u)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ, twoEq]
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hh := ENNReal.half_pos hε.ne'
  have hq := ENNReal.half_pos hh.ne'
  obtain ⟨R, hR, hA⟩ := ht _ hq
  have hu := Lp.memLp (value ⊤ 1 Exponent.two u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ, twoEq] at hu
  obtain ⟨S, hS⟩ := smallTail hu hq
  let T := max R S
  have hT : 0 < T := lt_of_lt_of_le hR (le_max_left _ _)
  let b : Domain d := WithLp.toLp 2 (fun _ => -T)
  have hsub : Metric.ball (0 : Domain d) T ⊆ (cube b (2*T) : Set (Domain d)) := by
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi : |x i| < T := lt_of_le_of_lt (PiLp.norm_apply_le x i) hx
    change -T < x i ∧ x i < -T + 2*T
    exact ⟨(abs_lt.mp hi).1, by linarith [(abs_lt.mp hi).2]⟩
  have hc := cubeCompact Exponent.two a u hw b (2*T) (by positivity) le_top
  simp only [twoEq] at hc
  filter_upwards [hA, ENNReal.tendsto_nhds_zero.mp hc _ hh] with j hj hjc
  refine (splitNorm _ (s := Metric.ball 0 T) measurableSet_ball).trans ?_
  have htail (r : ℝ) (hr : r ≤ T) :
      volume.restrict (Metric.ball (0 : Domain d) T)ᶜ ≤
        volume.restrict (Metric.ball 0 r)ᶜ :=
    Measure.restrict_mono (Set.compl_subset_compl.mpr (Metric.ball_subset_ball hr)) le_rfl
  refine le_trans (add_le_add
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans hjc)
    ((eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add
      ((eLpNorm_mono_measure _ (htail R (le_max_left _ _))).trans hj.le)
      ((eLpNorm_mono_measure _ (htail S (le_max_right _ _))).trans hS.le)))) ?_
  simp only [ENNReal.add_halves, le_refl]

set_option maxHeartbeats 800000 in
private theorem strongPower {d : ℕ} [NeZero d] {p : ℝ}
    (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (a : ℕ → Space d) (u : Space d)
    (hb : Bornology.IsBounded (Set.range a))
    (hv : Tendsto (fun j => value ⊤ 1 Exponent.two (a j)) atTop
        (𝓝 (value ⊤ 1 Exponent.two u))) :
    Tendsto (fun j => eLpNorm (scalar d (a j - u)) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
  obtain ⟨ha, ht⟩ := subcritical hp
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have ht0 := (parameters hd ha).1
  obtain ⟨C, hc, hC⟩ := interpolation d hd _ ha
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  let K := ‖grad d‖ * (B + ‖u‖)
  have hg (j : ℕ) : ‖grad d (a j - u)‖ ≤ K :=
    ((grad d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add_left (hB _ (Set.mem_range_self j)) _))
      (norm_nonneg (grad d)))
  have hs : Tendsto (fun j => scalar d (a j - u)) atTop (𝓝 0) := by
    have h := (coordinateLp ⊤ Exponent.two (0 : Fin 1)).continuous.continuousAt.tendsto.comp
      (hv.sub_const (value ⊤ 1 Exponent.two u))
    simpa only [Function.comp_def, scalar, ContinuousLinearMap.comp_apply, map_sub,
      sub_self, map_zero] using h
  let t := theta d (ENNReal.ofReal p)
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have hn : Tendsto (fun j => ‖scalar d (a j - u)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.norm
  have hl := ((Real.continuousAt_rpow_const 0 (1-t)
    (.inr hpos.le)).tendsto.comp hn).const_mul (C * K ^ t)
  simp only [Function.comp_def, Real.zero_rpow hpos.ne', mul_zero] at hl
  apply (ENNReal.tendsto_toReal_iff (fun j => (hC (a j - u)).1.eLpNorm_ne_top)
    ENNReal.zero_ne_top).mp
  rw [ENNReal.toReal_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => ENNReal.toReal_nonneg) (fun j => (hC _).2.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (hg j) ht0) hc.le) (by positivity)

theorem tightCompact : Specs.tightCompact := by
  intro d inst m p _ hp a hb hm ht
  have : CompleteSpace (Space d) := Sobolev.banach ⊤ Exponent.two
  have hr := Sobolev.reflexive (m := 1) (⊤ : Opens (Domain d)) Exponent.two
    (by norm_num [Exponent.two])
  obtain ⟨k, hk, u, hw⟩ := weakSubsequence hr a hb
  have hv := strongValue (fun j => a (k j)) u hw (by
    intro ε hε
    obtain ⟨R, hR, h⟩ := ht ε hε
    exact ⟨R, hR, hk.tendsto_atTop.eventually h⟩)
  refine ⟨k, hk, u, hw, hv, ?_, strongPower hp _ u
    (hb.subset (by rintro _ ⟨j, rfl⟩; exact Set.mem_range_self (k j))) hv⟩
  exact tendsto_nhds_unique (hv.norm.pow 2)
    (tendsto_const_nhds.congr (fun j => (hm (k j)).symm))

end FourVolumeAnalysis.AN17
