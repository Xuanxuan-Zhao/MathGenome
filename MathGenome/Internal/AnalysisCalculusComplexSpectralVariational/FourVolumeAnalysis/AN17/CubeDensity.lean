import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeDensity
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN17.CubeDensity
variable {d : ℕ}

/-- Approximate each open ball from within, keeping the ratios in a closed
neighborhood of the limit. This also handles measures charging spheres. -/
private theorem open_limit (ρ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) {a : ℝ≥0∞}
    (h : Tendsto (fun r => ρ (closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => ρ (ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 a) := by
  apply (closed_nhds_basis a).tendsto_right_iff.mpr
  rintro s ⟨hs, hc⟩
  obtain ⟨δ, hδ, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp (h hs)
  apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
  refine ⟨δ, hδ, ?_⟩
  intro r hr
  obtain ⟨u, hu, hur, ht⟩ := exists_seq_strictMono_tendsto r
  have he : (⋃ n, closedBall x (u n)) = ball x r := by
    refine Subset.antisymm (iUnion_subset fun n => closedBall_subset_ball (hur n)) ?_
    intro y hy
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds (mem_ball.mp hy))).exists
    exact mem_iUnion.mpr ⟨n, mem_closedBall.mpr (le_of_lt hn)⟩
  have hm (m : Measure (Fin d → ℝ)) :
      Tendsto (fun n => m (closedBall x (u n))) atTop (𝓝 (m (ball x r))) := by
    rw [← he]
    exact tendsto_measure_iUnion_atTop (s := fun n => closedBall x (u n))
      (fun _ _ hij => closedBall_subset_closedBall (hu.monotone hij))
  apply hc.mem_of_tendsto (ENNReal.Tendsto.div (hm ρ)
    (.inr (measure_ball_pos volume x hr.1).ne') (hm volume) (.inl measure_ball_ne_top))
  filter_upwards [ht.eventually (lt_mem_nhds hr.1)] with n hn
  exact hsub (show u n ∈ Ioo 0 δ from ⟨hn, (hur n).trans hr.2⟩)

private theorem one_density (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂volume, densityAt μ x := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin d)
  have hd := e.measurableEmbedding.rnDeriv_map μ volume
  rw [hp.map_eq] at hd
  have hb := Besicovitch.ae_tendsto_rnDeriv (μ.map e) volume
  have hb' := hp.quasiMeasurePreserving.ae hb
  filter_upwards [Measure.rnDeriv_lt_top μ volume, hd, hb'] with x hx hdx hbx
  refine ⟨hx, ?_⟩
  change (μ.map e).rnDeriv volume (e x) = μ.rnDeriv volume x at hdx
  rw [← hdx]
  have half : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.div_const (2 : ℝ) : Tendsto _ (𝓝 (0 : ℝ)) _) (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr using half_pos (mem_Ioi.mp hr)
  constructor
  · have ho := (open_limit (μ.map e) (e x) hbx).comp half
    simp only [Function.comp_def, Measure.map_apply e.measurable measurableSet_ball] at ho
    exact ho.congr (by
      intro r
      change _ = μ (e ⁻¹' ball (e x) (r / 2)) / volume (e ⁻¹' ball (e x) (r / 2))
      rw [hp.measure_preimage measurableSet_ball.nullMeasurableSet])
  · have hc := hbx.comp half
    simp only [Function.comp_def, Measure.map_apply e.measurable measurableSet_closedBall] at hc
    exact hc.congr (by
      intro r
      change _ = μ (e ⁻¹' closedBall (e x) (r / 2)) / volume (e ⁻¹' closedBall (e x) (r / 2))
      rw [hp.measure_preimage measurableSet_closedBall.nullMeasurableSet])

private theorem count_levels (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) :
    Set.Countable {r : ℝ | 0 < μ {y | f y = r / 2}} := by
  apply Measure.countable_meas_pos_of_disjoint_iUnion
    (As := fun r : ℝ => {y | f y = r / 2})
  · intro r
    exact (isClosed_eq hf continuous_const).measurableSet
  · intro r t h
    apply disjoint_left.mpr
    intro y (hy : f y = r / 2) (hz : f y = t / 2)
    exact h (by linarith)

/-- Simultaneous differentiation and continuity radii for the two limiting measures. -/
theorem pairDensity :
  ∀ {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ᵐ x ∂volume, densityAt μ x ∧ densityAt ν x) ∧
    (∀ s, (∫⁻ x in s, μ.rnDeriv volume x ∂volume) ≤ μ s ∧
          (∫⁻ x in s, ν.rnDeriv volume x ∂volume) ≤ ν s) ∧
    ∀ x, Set.Countable {r : ℝ | μ (frontier (cube x r)) ≠ 0 ∨ ν (frontier (cube x r)) ≠ 0 ∨
      μ (frontier (closedCube x r)) ≠ 0 ∨ ν (frontier (closedCube x r)) ≠ 0} := by
  intro n μ ν hμ hν
  refine ⟨(one_density μ).and (one_density ν),
    fun s => ⟨Measure.setLIntegral_rnDeriv_le s, Measure.setLIntegral_rnDeriv_le s⟩, ?_⟩
  intro x
  let f := fun y : EuclideanSpace ℝ (Fin n) => dist (WithLp.ofLp y) (WithLp.ofLp x)
  have hf : Continuous f := (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).dist continuous_const
  apply ((count_levels μ f hf).union (count_levels ν f hf)).mono
  intro r hr
  have ho : frontier (cube x r) ⊆ {y | f y = r / 2} :=
    frontier_lt_subset_eq hf continuous_const
  have hc : frontier (closedCube x r) ⊆ {y | f y = r / 2} :=
    frontier_le_subset_eq hf continuous_const
  rcases hr with h | h | h | h
  · exact .inl ((pos_iff_ne_zero.mpr h).trans_le (measure_mono ho))
  · exact .inr ((pos_iff_ne_zero.mpr h).trans_le (measure_mono ho))
  · exact .inl ((pos_iff_ne_zero.mpr h).trans_le (measure_mono hc))
  · exact .inr ((pos_iff_ne_zero.mpr h).trans_le (measure_mono hc))

end FourVolumeAnalysis.AN17.CubeDensity
