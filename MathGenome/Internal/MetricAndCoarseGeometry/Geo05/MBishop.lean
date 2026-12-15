import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MAnnulus
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadialInequality
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadialRatio
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MBishop

set_option autoImplicit false

noncomputable section

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace Geo05

open MDistortion (D V w)
open _root_.Specs.Geo05.MRadialInequality (IntervalEstimate)

universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem radial_intervalEstimate {K N : ℝ} {m : ProbabilityMeasure X}
    (hCD : CD K N m) (x : X) :
    IntervalEstimate (Measure.map (dist x) m.toMeasure) K N := by
  intro a b t ha hab hb ht ht'
  exact radial_annulus K N m hCD x a b ha hab hb ⟨t, ht.le, ht'.le⟩ ht ht'

omit [CompactSpace X] in
private theorem radial_ball_mass (m : ProbabilityMeasure X) (x : X) (r : ℝ) :
    (Measure.map (dist x) m.toMeasure) (Iio r) = m.toMeasure (Metric.ball x r) := by
  have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  rw [Measure.map_apply hd measurableSet_Iio]
  congr 1
  ext y
  simp [Metric.mem_ball, dist_comm]

omit [CompactSpace X] in
private theorem radial_closedBall_mass (m : ProbabilityMeasure X) (x : X) (r : ℝ) :
    (Measure.map (dist x) m.toMeasure) (Iic r) = m.toMeasure (Metric.closedBall x r) := by
  have hd : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  rw [Measure.map_apply hd measurableSet_Iic]
  congr 1
  ext y
  simp [Metric.mem_closedBall, dist_comm]

/-- Synthetic Bishop–Gromov comparison below the model cutoff. -/
theorem bishopGromov (K N : ℝ) (m : ProbabilityMeasure X) (hCD : CD K N m)
    (x : X) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hD : ENNReal.ofReal R < D K N) :
    (m.toMeasure (Metric.ball x r)).toReal / (m.toMeasure (Metric.ball x R)).toReal ≥
      V K N r / V K N R := by
  let ν := Measure.map (dist x) m.toMeasure
  let : IsFiniteMeasure ν := m.toMeasure.isFiniteMeasure_map (dist x)
  have hN := hCD.2.2.2.1
  let : m.toMeasure.IsOpenPosMeasure := hCD.2.2.1
  have hν : ν (Iio 0) = 0 := by
    rw [radial_ball_mass]
    simp [Metric.ball_zero]
  have hinterval : IntervalEstimate ν K N := radial_intervalEstimate hCD x
  have hDr := (ENNReal.ofReal_le_ofReal hrR.le).trans_lt hD
  have hnull := MRadialInequality.singleton_null ν K N hN hinterval r ⟨hr, hDr⟩
  have hratio := MRadialRatio.radialRatio K N ν hN hν
    (fun t ht f hf _ => MRadialInequality.lintegral_dilation ν K N t hN ht.1 ht.2
      hinterval (fun v => ENNReal.ofReal (f v)) hf.ennreal_ofReal) r R hr hrR hD
  have hsplit : ν.real (Iio R) = ν.real (Iio r) + ν.real (Ioo r R) := by
    have hd : Disjoint (Iio r) (Ico r R) :=
      disjoint_left.mpr fun _ ha hb => (not_lt_of_ge hb.1) ha
    have hco : ν (Ico r R) = ν (Ioo r R) := by
      rw [← Ioo_union_left hrR, measure_union
        (disjoint_left.mpr fun a ha hb => (ne_of_gt ha.1) (mem_singleton_iff.mp hb))
        (measurableSet_singleton r), hnull, add_zero]
    rw [← Iio_union_Ico_eq_Iio hrR.le, measureReal_union hd measurableSet_Ico]
    simp only [measureReal_def, hco]
  -- The full inner ball also includes any mass at the center.
  have hmono : ν.real (Ioo 0 r) ≤ ν.real (Iio r) :=
    measureReal_mono fun _ hu => hu.2
  have hVdiff : 0 ≤ V K N R - V K N r := by
    have hc := (MCoefficients.w_continuous K N hN).intervalIntegrable (μ := volume)
    have hadd : V K N r + (∫ u in r..R, w K N u) = V K N R :=
      intervalIntegral.integral_add_adjacent_intervals (hc 0 r) (hc r R)
    rw [← hadd, add_sub_cancel_left]
    exact intervalIntegral.integral_nonneg hrR.le fun u hu =>
      (MCoefficients.w_pos K N u (hr.trans_le hu.1)
        ((ENNReal.ofReal_le_ofReal hu.2).trans_lt hD)).le
  have hcross : V K N r * ν.real (Iio R) ≤ ν.real (Iio r) * V K N R := by
    have hmass := hratio.trans (mul_le_mul_of_nonneg_left hmono hVdiff)
    change V K N r * ν.real (Ioo r R) ≤ (V K N R - V K N r) * ν.real (Iio r) at hmass
    rw [hsplit]
    nlinarith only [hmass]
  have hmR : 0 < (m.toMeasure (Metric.ball x R)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos m.toMeasure x (hr.trans hrR)).ne'
      (measure_ne_top m.toMeasure _)
  have hVR : 0 < V K N R := (MCoefficients.V_pos K N R hN (hr.trans hrR) hD).2
  apply (div_le_div_iff₀ hVR hmR).2
  simpa only [measureReal_def, ν, radial_ball_mass] using hcross

/-- Synthetic Bishop–Gromov comparison for closed balls below the model cutoff. -/
theorem bishopGromov_closedBall (K N : ℝ) (m : ProbabilityMeasure X) (hCD : CD K N m)
    (x : X) (r R : ℝ) (hr : 0 < r) (hrR : r < R) (hD : ENNReal.ofReal R < D K N) :
    (m.toMeasure (Metric.closedBall x r)).toReal /
        (m.toMeasure (Metric.closedBall x R)).toReal ≥ V K N r / V K N R := by
  let ν := Measure.map (dist x) m.toMeasure
  let : IsFiniteMeasure ν := m.toMeasure.isFiniteMeasure_map (dist x)
  have hmass (s : ℝ) (hs : 0 < s) (hsD : ENNReal.ofReal s < D K N) :
      m.toMeasure (Metric.closedBall x s) = m.toMeasure (Metric.ball x s) := by
    have hnull : ν {s} = 0 :=
      MRadialInequality.singleton_null ν K N hCD.2.2.2.1 (radial_intervalEstimate hCD x)
        s ⟨hs, hsD⟩
    rw [← radial_closedBall_mass, ← radial_ball_mass]
    change ν (Iic s) = ν (Iio s)
    have hd : Disjoint (Iio s) {s} :=
      disjoint_left.mpr fun _ ha hb => (ne_of_lt ha) (mem_singleton_iff.mp hb)
    rw [← Iio_union_right, measure_union hd (measurableSet_singleton s), hnull, add_zero]
  rw [hmass r hr ((ENNReal.ofReal_le_ofReal hrR.le).trans_lt hD), hmass R (hr.trans hrR) hD]
  exact bishopGromov K N m hCD x r R hr hrR hD

end Geo05
