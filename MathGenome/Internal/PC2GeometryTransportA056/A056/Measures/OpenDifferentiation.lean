import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OpenDifferentiation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory Metric Filter Set
open scoped Topology MeasureTheory ENNReal

namespace A056
variable {d : ℕ} {μ : Measure (E d)} [IsLocallyFiniteMeasure μ]

/-- At a support point, every open-ball quotient is a limit of closed-ball
quotients from smaller positive radii. The numerator can be any measure. -/
theorem tendsto_ball_ratio_of_closedBall {x : E d} (hx : x ∈ μ.support)
    (ν : Measure (E d)) {a : ℝ≥0∞}
    (h : Tendsto (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => ν (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 a) := by
  intro s hs
  obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h ht)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, ?_⟩
  intro r hr
  obtain ⟨u, hu, hur, hlim⟩ := exists_seq_strictMono_tendsto' hr.1
  have heq : (⋃ n, closedBall x (u n)) = ball x r := by
    ext y
    simp only [mem_iUnion, mem_closedBall, mem_ball]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (hur n).2
    · intro hy
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hy)).exists
      exact ⟨n, le_of_lt hn⟩
  have hm (ρ : Measure (E d)) :
      Tendsto (fun n => ρ (closedBall x (u n))) atTop (𝓝 (ρ (ball x r))) := by
    rw [← heq]
    exact tendsto_measure_iUnion_atTop (fun _ _ hij => closedBall_subset_closedBall (hu.monotone hij))
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hr.1)
  apply hts
  apply htc.mem_of_tendsto (ENNReal.Tendsto.div (hm ν) (.inr hp.ne') (hm μ)
    (.inl measure_ball_lt_top.ne))
  exact Eventually.of_forall fun n => hsub (show u n ∈ Ioo 0 δ from
    ⟨(hur n).1, (hur n).2.trans hr.2⟩)

theorem ae_tendsto_ball_rnDeriv (ν μ : Measure (E d)) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ν (ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 (ν.rnDeriv μ x)) := by
  filter_upwards [Measure.support_mem_ae (μ := μ), Besicovitch.ae_tendsto_rnDeriv ν μ] with x hx h
  exact tendsto_ball_ratio_of_closedBall hx ν h

theorem ae_tendsto_ball_average_norm_sub {F : Type} [NormedAddCommGroup F]
    {f : E d → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Measure.support_mem_ae (μ := μ),
    (Besicovitch.vitaliFamily μ).ae_tendsto_lintegral_enorm_sub_div hf] with x hx h
  let ν := μ.withDensity (fun y => ‖f y - f x‖ₑ)
  have hc : Tendsto (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ν, withDensity_apply _ measurableSet_closedBall, Function.comp_def] using
      h.comp (Besicovitch.tendsto_filterAt μ x)
  have ho := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_ball_ratio_of_closedBall hx ν hc)
  rw [ENNReal.toReal_zero] at ho
  apply ho.congr'
  refine Eventually.of_forall fun r => ?_
  have hi : IntegrableOn f (ball x r) μ :=
    (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have ha : IntegrableOn (fun y => (‖f y - f x‖₊ : ℝ)) (ball x r) μ := by
    simp_rw [coe_nnnorm]
    exact (hi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
  simp only [Function.comp_apply, ν, withDensity_apply _ measurableSet_ball,
    ENNReal.toReal_div, setAverage_eq, div_eq_inv_mul]
  dsimp [enorm]
  rw [lintegral_coe_eq_integral _ ha, ENNReal.toReal_ofReal (by positivity)]
  simp only [coe_nnnorm, measureReal_def]

end A056
