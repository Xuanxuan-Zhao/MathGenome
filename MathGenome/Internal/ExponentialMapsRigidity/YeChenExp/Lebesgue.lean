import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Lebesgue
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace YeChenExp

private theorem ae_closedBall_eq_disk (x : ℂ) (r : ℝ) :
    closedBall x r =ᵐ[planeArea] disk x r := by
  have h : ∀ᵐ y ∂planeArea, y ∉ sphere x r := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere planeArea x r
  filter_upwards [h] with y hy
  change (y ∈ closedBall x r) = (y ∈ ball x r)
  simp only [mem_closedBall, mem_ball, mem_sphere] at hy ⊢
  exact propext ⟨fun hle => lt_of_le_of_ne hle hy, le_of_lt⟩

private theorem closedBall_area_real (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea.real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  rw [mul_comm]
  rfl

private theorem center_mem_closedBall_eventually (x : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ closedBall x (1 * r) := by
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mem_closedBall_self (by simpa only [one_mul] using (mem_Ioi.mp hr).le)

theorem ae_lebesgue_point : Specs.YeChenExp.Lebesgue.ae_lebesgue_point_type := by
  intro f hf
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub planeArea hf 1] with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (center_mem_closedBall_eventually x)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := mem_Ioi.mp hr
  simp only [id_eq, setAverage_eq, smul_eq_mul, closedBall_area_real x hr'.le,
    setIntegral_congr_set (ae_closedBall_eq_disk x r), div_eq_inv_mul]

theorem ae_density_one : Specs.YeChenExp.Lebesgue.ae_density_one_type := by
  intro s _
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div planeArea s 1] with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (center_mem_closedBall_eventually x)
  have hReal := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h
  rw [ENNReal.toReal_one] at hReal
  apply hReal.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := mem_Ioi.mp hr
  have hInter := EventuallyEqSet.inter (EventuallyEqSet.refl (ae planeArea) s)
    (ae_closedBall_eq_disk x r)
  simp only [Function.comp_apply, id_eq, ENNReal.toReal_div, ← measureReal_def,
    closedBall_area_real x hr'.le, measureReal_congr hInter]

theorem exists_positive_compact_subset :
    Specs.YeChenExp.Lebesgue.exists_positive_compact_subset_type := by
  intro s P hs hpos hP
  let t := {x ∈ s | P x}
  have hts : t =ᵐ[planeArea] s := by
    filter_upwards [ae_imp_of_ae_restrict hP] with x hx
    change (x ∈ s ∧ P x) = (x ∈ s)
    exact propext ⟨And.left, fun h => ⟨h, hx h⟩⟩
  obtain ⟨u, hut, hu, hus⟩ := (hs.congr hts.symm).exists_measurable_subset_ae_eq
  have hupos : 0 < planeArea u := by
    rwa [measure_congr (hus.trans hts)]
  obtain ⟨K, hKu, hK, hKpos⟩ := hu.exists_lt_isCompact hupos
  refine ⟨K, fun x hx => (hut (hKu hx)).1, hK, hK.isBounded, hKpos, ?_⟩
  exact fun x hx => (hut (hKu hx)).2

end YeChenExp
