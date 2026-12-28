import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeLimit
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open VariationalNotes.Sobolev MeasureTheory TopologicalSpace Filter Set Metric
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17.CubeLimit

variable {d m : ℕ} (p : Exponent)
private abbrev BoxSpace (d : ℕ) := Fin d → ℝ

private lemma comparison (u v b : Gradient m d) :
    ‖u - v‖ ^ p.real ≤ (2 : ℝ) ^ p.real * (‖u - b‖ ^ p.real + ‖v - b‖ ^ p.real) := by
  have H : ‖u - v‖ ≤ 2 * max ‖u - b‖ ‖v - b‖ := by
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub u b v).trans (by
      rw [norm_sub_rev b v]
      exact add_le_add (le_max_left ..) (le_max_right ..))
  refine (Real.rpow_le_rpow (norm_nonneg _) H p.pos.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖u - b‖ ‖v - b‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

variable {Z : BoxSpace d → Gradient m d}

private lemma local_power (hZ : MemLp Z p.ennreal volume) (b : Gradient m d) :
    LocallyIntegrable (fun y => ‖Z y - b‖ ^ p.real) volume := by
  apply locallyIntegrable_iff.mpr
  intro k hk
  have : IsFiniteMeasure ((volume : Measure (BoxSpace d)).restrict k) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  simpa only [IntegrableOn, Exponent.toReal, Pi.sub_apply] using
    ((hZ.restrict k).sub (memLp_const b)).integrable_norm_rpow'

private lemma avg_bound (hZ : MemLp Z p.ennreal volume) (x : BoxSpace d)
    (b : Gradient m d) {r : ℝ} (hr : 0 < r) :
    (⨍ y in closedBall x r, ‖Z y - Z x‖ ^ p.real) ≤
      (2 : ℝ) ^ p.real * ((⨍ y in closedBall x r, ‖Z y - b‖ ^ p.real) +
        ‖Z x - b‖ ^ p.real) := by
  let μ := (volume : Measure (BoxSpace d)).restrict (closedBall x r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi (a : Gradient m d) : Integrable (fun y => ‖Z y - a‖ ^ p.real) μ :=
    (local_power p hZ a).integrableOn_isCompact (isCompact_closedBall x r)
  have hc : Integrable (fun _ => ‖Z x - b‖ ^ p.real) μ := integrable_const _
  refine le_trans (integral_mono (hi (Z x)).to_average
    (((hi b).add hc).const_mul ((2 : ℝ) ^ p.real)).to_average
    (fun y => comparison p (Z y) (Z x) b)) ?_
  change (⨍ y, (2 : ℝ) ^ p.real * ((fun z => ‖Z z - b‖ ^ p.real) +
    (fun _ : BoxSpace d => ‖Z x - b‖ ^ p.real)) y ∂μ) ≤ _
  rw [average_const_mul, average_add (hi b) hc]
  unfold μ
  rw [setAverage_const (measure_closedBall_pos volume x hr).ne'
    (measure_closedBall_lt_top.ne)]

private lemma box_limit (hZ : MemLp Z p.ennreal volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ =>
      ⨍ y in ball x r, ‖Z y - Z x‖ ^ p.real) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s, hs, hd⟩ := exists_countable_dense (Gradient m d)
  have hall : ∀ᵐ x ∂volume, ∀ b ∈ s, Tendsto (fun r : ℝ =>
      ⨍ y in closedBall x r, ‖Z y - b‖ ^ p.real) (𝓝[>] 0) (𝓝 (‖Z x - b‖ ^ p.real)) := by
    apply (ae_ball_iff hs).mpr
    intro b _
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume
      (local_power p hZ b) 0] with x hx
    exact hx (fun _ => x) id tendsto_id (Eventually.of_forall fun r =>
      mem_closedBall_self (by simp))
  filter_upwards [hall] with x hx
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun r => ha.trans_le (average_nonneg (fun y =>
      Real.rpow_nonneg (norm_nonneg _) _))
  intro a ha
  let f := fun b : Gradient m d => (2 : ℝ) ^ p.real *
    (‖Z x - b‖ ^ p.real + ‖Z x - b‖ ^ p.real)
  have hf : Continuous f := by
    have hp := p.pos
    unfold f
    fun_prop
  have hm : Z x ∈ f ⁻¹' Iio a := by
    simpa [f, Real.zero_rpow p.pos.ne'] using ha
  obtain ⟨b, hb, hbs⟩ := hd.inter_open_nonempty _ (isOpen_Iio.preimage hf) ⟨_, hm⟩
  have ht := ((hx b hbs).add_const (‖Z x - b‖ ^ p.real)).const_mul ((2 : ℝ) ^ p.real)
  filter_upwards [ht.eventually (gt_mem_nhds (show f b < a from hb)),
    self_mem_nhdsWithin] with r hr (hr' : 0 < r)
  have he : ball x r =ᵐ[volume] closedBall x r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall (by
      rw [volume.addHaar_ball_of_pos x hr', volume.addHaar_closedBall x hr'.le])
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [Measure.restrict_congr_set he]
  exact (avg_bound p hZ x b hr').trans_lt hr

private lemma transfer (s : Set (BoxSpace d)) (hs : MeasurableSet s)
    (g : BoxSpace d → ℝ) :
    (⨍ y in (WithLp.ofLp ⁻¹' s : Set (Domain d)), g y.ofLp) = ⨍ y in s, g y := by
  have h := PiLp.volume_preserving_ofLp (Fin d)
  have he : MeasurableEmbedding (@WithLp.ofLp 2 (BoxSpace d)) :=
    (MeasurableEquiv.toLp 2 (BoxSpace d)).symm.measurableEmbedding
  rw [setAverage_eq, setAverage_eq, h.setIntegral_preimage_emb he g s,
    Measure.real, Measure.real, h.measure_preimage hs.nullMeasurableSet]

theorem ae_cube_limit : Spec.AverageLimit := by
  intro d m Ω p Z hZ
  let W := (Ω : Set (Domain d)).indicator Z
  have hw : MemLp W p.ennreal volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hZ
  have hbox := box_limit p (hw.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d)))
  rw [domainMeasure, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [(PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.tendsto_ae.eventually
    hbox] with x hx hxΩ
  have hhalf : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id)).div_const (2 : ℝ)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact half_pos hr
  have hopen : IsOpen ((WithLp.toLp 2) ⁻¹' (Ω : Set (Domain d))) :=
    Ω.isOpen.preimage (PiLp.continuous_toLp _ _)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen x.ofLp hxΩ
  refine (hx.comp hhalf).congr' ?_
  filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin hhalf).eventually (gt_mem_nhds hδ)] with r (hr : r / 2 < δ)
  let g := fun y : BoxSpace d => ‖W (WithLp.toLp 2 y) - W x‖ ^ p.real
  change (⨍ y in ball x.ofLp (r / 2), g y) = _
  rw [← transfer _ measurableSet_ball g]
  apply average_congr
  filter_upwards [ae_restrict_mem (measurableSet_ball.preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable)] with y hy
  have hyΩ : y ∈ Ω := hsub (ball_subset_ball hr.le hy)
  change ‖W y - W x‖ ^ p.real = _
  rw [show W y = Z y from indicator_of_mem hyΩ _, show W x = Z x from indicator_of_mem hxΩ _]

end FourVolumeAnalysis.AN17.CubeLimit
