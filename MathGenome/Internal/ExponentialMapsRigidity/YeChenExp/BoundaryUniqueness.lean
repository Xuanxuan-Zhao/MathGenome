import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.BoundaryUniqueness
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section

open Filter MeasureTheory Set Metric MeromorphicOn Real
open scoped ENNReal Topology

namespace YeChenExp

private abbrev angleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

-- In Jensen’s formula the zeros away from the center contribute nonnegative terms.
private theorem log_average_lower_bound {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) :
    ∃ L : ℝ, ∀ R : ℝ, 1 / 2 < R → R < 1 →
      L ≤ circleAverage (fun z => Real.log ‖f z‖) 0 R := by
  let m : ℝ := (analyticOrderAt f 0).toNat
  refine ⟨m * Real.log (1 / 2) + Real.log ‖meromorphicTrailingCoeffAt f 0‖, ?_⟩
  intro R hhalf hR
  have hpos : 0 < R := by linarith
  have hsub : closedBall (0 : ℂ) |R| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rwa [abs_of_pos hpos])
  have hA := hf.mono hsub
  have hcenter : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := mem_closedBall_self (abs_nonneg R)
  have hdiv : (divisor f (closedBall 0 |R|) 0 : ℝ) = m := by
    rw [hA.divisor_apply hcenter]
    dsimp [m]
    cases analyticOrderAt f 0 using ENat.recTopCoe <;> simp
  rw [hA.meromorphicOn.circleAverage_log_norm hpos.ne', hdiv]
  have hsum : 0 ≤ ∑ᶠ u, (divisor f (closedBall 0 |R|) u : ℝ) *
      Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |R|
    · have hD : 0 ≤ divisor f (closedBall 0 |R|) u := hA.divisor_nonneg u
      apply mul_nonneg (by exact_mod_cast hD)
      by_cases hz : u = 0
      · simp [hz]
      · apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz)))]
        simpa [mem_closedBall, dist_eq_norm, abs_of_pos hpos] using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf.le
  linarith [mul_le_mul_of_nonneg_left hlog hm]

private theorem ae_circle_nonzero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) {w : ℂ} (hw : w ∈ ball 0 1)
    (hfw : f w ≠ 0) {R : ℝ} (hR : 0 < R) (hR₁ : R < 1) :
    ∀ᵐ θ ∂angleMeasure, f (circleMap 0 R θ) ≠ 0 := by
  have hs : sphere (0 : ℂ) |R| ⊆ ball 0 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball (by rwa [abs_of_pos hR]))
  have hne : ∀ᶠ z in codiscreteWithin (ball (0 : ℂ) 1), f z ≠ 0 := by
    exact hf.preimage_zero_mem_codiscreteWithin hfw hw (isConnected_ball (by norm_num))
  have hθ := circleMap_preimage_codiscrete hR.ne' (codiscreteWithin_mono hs hne)
  exact ae_restrict_le_codiscreteWithin measurableSet_Ioc
    (codiscreteWithin_mono (subset_univ _) hθ)

private theorem ae_radial_limit_ne_zero {f : ℂ → ℂ} {r : ℕ → ℝ} {g : ℝ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball 0 1)) {w : ℂ} (hw : w ∈ ball 0 1)
    (hfw : f w ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ M)
    (hr : ∀ n, 0 ≤ r n ∧ r n < 1) (hrlim : Tendsto r atTop (𝓝 1))
    (hlim : ∀ᵐ θ ∂angleMeasure,
      Tendsto (fun n => f (circleMap 0 (r n) θ)) atTop (𝓝 (g θ))) :
    ∀ᵐ θ ∂angleMeasure, g θ ≠ 0 := by
  let A : ℕ → ℝ → ℝ := fun n θ => Real.log M - Real.log ‖f (circleMap 0 (r n) θ)‖
  let G : ℕ → ℝ → ℝ≥0∞ := fun n θ => ENNReal.ofReal (A n θ)
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hlog_int (n : ℕ) :
      Integrable (fun θ => Real.log ‖f (circleMap 0 (r n) θ)‖) angleMeasure := by
    have hsub : sphere (0 : ℂ) |r n| ⊆ ball 0 1 :=
      sphere_subset_closedBall.trans
        (closedBall_subset_ball (by simpa only [abs_of_nonneg (hr n).1] using (hr n).2))
    have hlog : CircleIntegrable (fun z => Real.log ‖f z‖) 0 (r n) :=
      (hf.mono hsub).meromorphicOn.circleIntegrable_log_norm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).mp hlog
  have hA_int (n : ℕ) : Integrable (A n) angleMeasure :=
    (integrable_const _).sub (hlog_int n)
  have hG (n : ℕ) : AEMeasurable (G n) angleMeasure :=
    (hA_int n).aemeasurable.ennreal_ofReal
  obtain ⟨L, hL⟩ := log_average_lower_bound hf
  have hbound : ∀ᶠ n in atTop, (∫⁻ θ, G n θ ∂angleMeasure) ≤
      ENNReal.ofReal ((2 * Real.pi) * (Real.log M - L)) := by
    filter_upwards [hrlim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))]
      with n hn
    have hnonneg : 0 ≤ᵐ[angleMeasure] A n := by
      refine Eventually.of_forall fun θ => sub_nonneg.mpr ?_
      have hx : circleMap 0 (r n) θ ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (hr n).2 (sphere_subset_closedBall
          (circleMap_mem_sphere 0 (hr n).1 θ))
      rcases eq_zero_or_norm_pos (f (circleMap 0 (r n) θ)) with hz | hz
      · simpa [hz] using Real.log_nonneg hM
      · exact Real.log_le_log hz (hb _ hx)
    rw [← ofReal_integral_eq_lintegral_ofReal (hA_int n) hnonneg]
    apply ENNReal.ofReal_le_ofReal
    have haver := hL (r n) hn (hr n).2
    rw [circleAverage_def, intervalIntegral.integral_of_le hπ, smul_eq_mul] at haver
    have hπpos : 0 < 2 * Real.pi := by positivity
    have hlog : L * (2 * Real.pi) ≤
        ∫ θ in Ioc 0 (2 * Real.pi), Real.log ‖f (circleMap 0 (r n) θ)‖ := by
      apply (le_div_iff₀ hπpos).mp
      rwa [div_eq_mul_inv, mul_comm]
    change (∫ θ, (Real.log M - Real.log ‖f (circleMap 0 (r n) θ)‖) ∂angleMeasure) ≤ _
    rw [integral_sub (integrable_const _) (hlog_int n), integral_const]
    simp only [angleMeasure, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hπ, smul_eq_mul]
    linarith
  -- Fatou gives a finite integral for the lower limit of the nonnegative functions.
  have hfinite : (∫⁻ θ, liminf (fun n => G n θ) atTop ∂angleMeasure) ≠ ⊤ := by
    apply ne_of_lt
    exact ((lintegral_liminf_le' hG).trans
      (liminf_le_of_frequently_le' hbound.frequently)).trans_lt ENNReal.ofReal_lt_top
  have hnonzero : ∀ᵐ θ ∂angleMeasure, ∀ n, 0 < r n → f (circleMap 0 (r n) θ) ≠ 0 := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : 0 < r n
    · filter_upwards [ae_circle_nonzero hf hw hfw hn (hr n).2] with θ hθ using fun _ => hθ
    · exact Eventually.of_forall fun _ h => (hn h).elim
  filter_upwards [hlim, hnonzero, ae_lt_top' (AEMeasurable.liminf hG) hfinite]
    with θ hθ hθne hθfin
  intro hz
  have hnorm : Tendsto (fun n => ‖f (circleMap 0 (r n) θ)‖) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [hz] using hθ.norm, ?_⟩
    filter_upwards [hrlim.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
    exact norm_pos_iff.mpr (hθne n hn)
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hnorm
  have hA : Tendsto (fun n => A n θ) atTop atTop := by
    refine tendsto_atTop.mpr fun x => ?_
    filter_upwards [(tendsto_atBot.mp hlog) (Real.log M - x)] with n hn
    change x ≤ Real.log M - Real.log ‖f (circleMap 0 (r n) θ)‖
    exact le_sub_comm.mp hn
  have htop : liminf (fun n => G n θ) atTop = ⊤ :=
    (ENNReal.tendsto_ofReal_atTop.comp hA).liminf_eq
  exact hθfin.ne htop

/-- Boundary values along the given radii avoid every prescribed countable set almost everywhere. -/
theorem radial_boundary_avoids_countable :
    Specs.YeChenExp.BoundaryUniqueness.radial_boundary_avoids_countable_type := by
  intro b r bStar S hb hbdd hnc hr _ hrlim hlim hS
  have hb' : AnalyticOnNhd ℂ b (ball 0 1) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hb.2 z hz).differentiableWithinAt) hb.1
  have havoid : ∀ᵐ θ ∂angleMeasure, ∀ c ∈ S, bStar θ ≠ c := by
    rw [ae_ball_iff hS]
    intro c _
    let f : ℂ → ℂ := fun z => b z - c
    obtain ⟨z, hz, w, hw, hzw⟩ := hnc
    have hfne : ∃ u ∈ ball (0 : ℂ) 1, f u ≠ 0 := by
      by_cases hc : b z = c
      · exact ⟨w, hw, sub_ne_zero.mpr (hc ▸ hzw.symm)⟩
      · exact ⟨z, hz, sub_ne_zero.mpr hc⟩
    obtain ⟨u, hu, hfu⟩ := hfne
    obtain ⟨B, hB⟩ := hbdd
    let M : ℝ := max 1 (B + ‖c‖)
    have hf : AnalyticOnNhd ℂ f (ball 0 1) := hb'.sub analyticOnNhd_const
    have hMf : ∀ v ∈ ball (0 : ℂ) 1, ‖f v‖ ≤ M := by
      intro v hv
      exact (norm_sub_le _ _).trans ((add_le_add_left (hB v hv) _).trans (le_max_right _ _))
    have hfLim : ∀ᵐ θ ∂angleMeasure,
        Tendsto (fun n => f (circleMap 0 (r n) θ)) atTop (𝓝 (bStar θ - c)) := by
      filter_upwards [hlim] with θ hθ using hθ.sub tendsto_const_nhds
    filter_upwards [ae_radial_limit_ne_zero hf hu hfu (le_max_left _ _) hMf hr hrlim hfLim]
      with θ hθ using sub_ne_zero.mp hθ
  exact havoid.mono fun θ hθ hmem => hθ _ hmem rfl

end YeChenExp
