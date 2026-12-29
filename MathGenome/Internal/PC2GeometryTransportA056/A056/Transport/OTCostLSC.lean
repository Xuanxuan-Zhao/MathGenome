import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCostLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegralRules
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace A056.OT

private lemma tail_length (a : ℝ≥0∞) :
    (volume.restrict (Ioi (0 : ℝ))) {t | ENNReal.ofReal t < a} = a := by
  by_cases ha : a = ∞
  · simp [ha, Real.volume_Ioi]
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} := measurableSet_lt measurable_id.ennreal_ofReal measurable_const
  rw [Measure.restrict_apply hm]
  have e : {t : ℝ | ENNReal.ofReal t < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
    ext t
    exact ⟨fun h => ⟨h.2, (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt h.2) ha).mp h.1⟩,
      fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt h.1) ha).mpr h.2, h.1⟩⟩
  rw [e, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

private lemma layer {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t : ℝ in Ioi 0, μ {x | ENNReal.ofReal t < f x} := by
  let s := {z : X × ℝ | ENNReal.ofReal z.2 < f z.1}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_snd.ennreal_ofReal (hf.comp measurable_fst)
  let g := fun (x : X) (t : ℝ) => s.indicator (1 : X × ℝ → ℝ≥0∞) (x,t)
  calc
    _ = ∫⁻ x, ∫⁻ t : ℝ in Ioi 0, g x t ∂volume ∂μ := by
      apply lintegral_congr
      intro x
      exact (tail_length (f x)).symm.trans (lintegral_indicator_one
        (measurableSet_lt measurable_id.ennreal_ofReal (measurable_const (a := f x)))).symm
    _ = ∫⁻ t : ℝ in Ioi 0, ∫⁻ x, g x t ∂μ := by
      apply lintegral_lintegral_swap
      exact (measurable_one.indicator hs).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      exact lintegral_indicator_one (measurableSet_lt (measurable_const (a := ENNReal.ofReal t)) hf)

private lemma nonneg_bound {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    (hp : Tendsto p atTop (𝓝 q)) {f : X → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    ∫⁻ x, f x ∂(q : Measure X) ≤ liminf (fun n => ∫⁻ x, f x ∂(p n : Measure X)) atTop := by
  simp_rw [layer _ hf.measurable]
  let G := fun t : ℝ => {x | ENNReal.ofReal t < f x}
  refine le_trans (b := ∫⁻ t : ℝ in Ioi 0,
    liminf (fun n => (p n : Measure X) (G t)) atTop) ?_ ?_
  · exact lintegral_mono fun t =>
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp (hf.isOpen_preimage _)
  · exact lintegral_liminf_le fun n => Antitone.measurable
      (fun s t hst => measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx)

theorem integral_le_liminf : Spec.integral_le_liminf := by
  intro X _ _ _ _ _ _ p q h b hp hh hb
  let f := fun x => (h x - (b : EReal)).toENNReal
  have hs : LowerSemicontinuous (fun x => h x - (b : EReal)) := by
    apply hh.add' (g := fun _ => -(b : EReal)) lowerSemicontinuous_const
    intro x
    exact EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))
  have hf : LowerSemicontinuous f :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous hs
      (fun _ _ hle => EReal.toENNReal_le_toENNReal hle)
  let T := fun a : ℝ≥0∞ => (a : EReal) + (b : EReal)
  have hm : Monotone T := fun _ _ hab =>
    add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab) _
  have hc : Continuous T := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact (EReal.continuousAt_add (p := ((a : EReal), (b : EReal)))
      (.inr (EReal.coe_ne_bot b)) (.inr (EReal.coe_ne_top b))).comp
        (f := fun x : ℝ≥0∞ => ((x : EReal), (b : EReal)))
        (continuous_coe_ennreal_ereal.prodMk (continuous_const (y := (b : EReal)))).continuousAt
  have shift (r : ProbabilityMeasure X) :
      integral (r : Measure X) h = T (∫⁻ x, f x ∂(r : Measure X)) := by
    rw [(integral_shift (μ := (r : Measure X)) hh.measurable hb).2]
    simp [T, f]
  simp_rw [shift]
  exact (hm (nonneg_bound hp hf)).trans_eq
    (hm.map_liminf_of_continuousAt (F := atTop)
      (fun n => ∫⁻ x, f x ∂(p n : Measure X)) hc.continuousAt)

end A056.OT
