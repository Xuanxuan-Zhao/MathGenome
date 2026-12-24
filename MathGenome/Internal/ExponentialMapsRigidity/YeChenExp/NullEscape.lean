import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NullEscape
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.EscapeHole
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Lebesgue

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

local notation "A" => (4 * Real.pi)
local notation "q" => ((40 - A)⁻¹)

private theorem measurable_rightOrbitSet (c : ℂ) : MeasurableSet (rightOrbitSet c) := by
  have hf : Continuous (f c) := continuous_iff_continuousAt.mpr
    fun z => (hasDerivAt_f c z).continuousAt
  change MeasurableSet {x | ∀ j : ℕ, 40 < ((f c)^[j] x).re}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    (isOpen_lt continuous_const (Complex.continuous_re.comp (hf.iterate j))).measurableSet

private theorem rightOrbit_hole_area {c x : ℂ} (hc : c ≠ 0) (hx : x ∈ rightOrbitSet c)
    (n : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ q ^ n ∧
      ENNReal.ofReal (Real.pi * (4 / 27 : ℝ)^2 * t^2) ≤
        planeArea (disk x (2 * A * t) \ rightOrbitSet c) := by
  obtain ⟨g, _, _, _, ht, hbound, θ, _, _, _, hsub, harea⟩ := escape_hole c hc x hx n
  exact ⟨‖deriv g ((f c)^[n] x)‖, ht, hbound, harea.trans (measure_mono hsub)⟩

private theorem disk_density_bound {c x : ℂ} {t : ℝ} (ht : 0 < t)
    (hhole : ENNReal.ofReal (Real.pi * (4 / 27 : ℝ)^2 * t^2) ≤
      planeArea (disk x (2 * A * t) \ rightOrbitSet c)) :
    planeArea.real (rightOrbitSet c ∩ disk x (2 * A * t)) /
      (Real.pi * (2 * A * t)^2) ≤ 1 - (4 / 27 : ℝ)^2 / (2 * A)^2 := by
  let r := 2 * A * t
  let B := disk x r
  have hpi := Real.pi_pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hfinite : planeArea B ≠ ∞ := by
    change volume (Metric.ball x r) ≠ ∞
    rw [Complex.volume_ball]
    finiteness
  have harea : planeArea.real B = Real.pi * r ^ 2 := by
    change (volume (Metric.ball x r)).toReal = _
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, mul_comm]
    rfl
  have hsplit := measureReal_inter_add_sdiff (μ := planeArea)
    (s := B) (measurable_rightOrbitSet c) hfinite
  have hlower := ENNReal.toReal_mono
    (measure_ne_top_of_subset sdiff_subset hfinite) hhole
  rw [ENNReal.toReal_ofReal (by positivity)] at hlower
  change Real.pi * (4 / 27 : ℝ)^2 * t^2 ≤ planeArea.real (B \ rightOrbitSet c) at hlower
  change planeArea.real (rightOrbitSet c ∩ B) / (Real.pi * r^2) ≤ _
  apply (div_le_iff₀ (by positivity)).2
  have hscale : (4 / 27 : ℝ)^2 / (2 * A)^2 * (Real.pi * r^2) =
      Real.pi * (4 / 27 : ℝ)^2 * t^2 := by
    dsimp [r]
    have hA : 2 * A ≠ 0 := by positivity
    field_simp
  rw [sub_mul, one_mul, hscale, ← harea, ← hsplit, inter_comm B]
  linarith

private theorem rightOrbitSet_area_zero {c : ℂ} (hc : c ≠ 0) :
    planeArea (rightOrbitSet c) = 0 := by
  classical
  have hmeas := measurable_rightOrbitSet c
  have hdensity := ae_density_one (rightOrbitSet c) hmeas.nullMeasurableSet
  have hfalse : ∀ᵐ _ ∂planeArea.restrict (rightOrbitSet c), False := by
    filter_upwards [hdensity, ae_restrict_mem hmeas] with x hx hmem
    choose t ht htbound hhole using rightOrbit_hole_area hc hmem
    have hgap : 1 < 40 - A := by linarith [Real.pi_lt_four]
    have hqpos : 0 ≤ q := inv_nonneg.mpr (by linarith)
    have hqlt : q < 1 := inv_lt_one_of_one_lt₀ hgap
    have htzero : Tendsto t atTop (𝓝 0) :=
      squeeze_zero (fun n => (ht n).le) htbound
        (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos hqlt)
    have hrzero : Tendsto (fun n => 2 * A * t n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * A)).mul htzero
      · exact Eventually.of_forall fun n => mem_Ioi.mpr (by have := ht n; positivity)
    have hle := le_of_tendsto (hx.comp hrzero)
      (Eventually.of_forall fun n => disk_density_bound (ht n) (hhole n))
    have hpos : 0 < (4 / 27 : ℝ)^2 / (2 * A)^2 := by positivity
    linarith
  simpa only [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] using hfalse

private theorem iterate_preimage_area_zero {c : ℂ} (hc : c ≠ 0) (n : ℕ)
    {s : Set ℂ} (hs : planeArea s = 0) : planeArea (((f c)^[n]) ⁻¹' s) = 0 := by
  have h := iterate_conformal hc n
  have hnonconstant (x : ℂ) (_ : x ∈ (univ : Set ℂ)) :
      ∃ y ∈ connectedComponentIn univ x, (f c)^[n] y ≠ (f c)^[n] x := by
    by_contra! hconst
    have heq : (f c)^[n] = fun _ => (f c)^[n] x := by
      funext y
      apply hconst
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ y
    have hderiv := h.2 x (mem_univ x)
    rw [heq, deriv_const] at hderiv
    exact hderiv rfl
  simpa only [univ_inter] using preimage_null univ ((f c)^[n]) h.1 hnonconstant s hs

theorem null_escape : Specs.YeChenExp.NullEscape.null_escape_type := by
  intro c hc
  apply measure_mono_null (t := ⋃ n : ℕ, ((f c)^[n]) ⁻¹' rightOrbitSet c)
  · intro x hx
    change Tendsto (fun n : ℕ => ‖(f c)^[n] x‖) atTop atTop at hx
    obtain ⟨m, hm⟩ := eventually_atTop.1
      (tendsto_atTop.1 hx (‖c‖ * Real.exp 40 + 1))
    refine mem_iUnion.2 ⟨m, ?_⟩
    change ∀ j : ℕ, 40 < ((f c)^[j] ((f c)^[m] x)).re
    intro j
    have hlarge := hm (j + m + 1) (by omega)
    rw [iterate_succ_apply', iterate_add_apply, f, norm_mul, Complex.norm_exp] at hlarge
    by_contra! hsmall
    have hle := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsmall) (norm_nonneg c)
    linarith
  · exact measure_iUnion_null_iff.2 fun n =>
      iterate_preimage_area_zero hc n (rightOrbitSet_area_zero hc)

end YeChenExp
