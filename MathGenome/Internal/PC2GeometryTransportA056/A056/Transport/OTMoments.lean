import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory
namespace A056.OT

theorem momentPowerBound : Spec.momentPowerBound := by
  unfold Spec.momentPowerBound
  intro p a b hp ha hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hp

private theorem viaCenter {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ρ : Measure Y} {p : ℝ} (hp : 1 ≤ p)
    (o : X) {f g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (h₁ : Integrable (fun y => dist o (f y) ^ p) ρ)
    (h₂ : Integrable (fun y => dist o (g y) ^ p) ρ) :
    Integrable (fun y => dist (f y) (g y) ^ p) ρ := by
  refine ((h₁.add h₂).const_mul ((2 : ℝ) ^ (p - 1))).mono_nonneg
    (((hf.dist hg).rpow_const fun _ => Or.inr (zero_le_one.trans hp)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) ?_
  apply Filter.Eventually.of_forall
  intro y
  have h := dist_triangle (f y) o (g y)
  rw [dist_comm (f y) o] at h
  exact (Real.rpow_le_rpow dist_nonneg h (zero_le_one.trans hp)).trans
    (momentPowerBound hp dist_nonneg dist_nonneg)

theorem momentAtIff : Spec.momentAtIff := by
  unfold Spec.momentAtIff
  intro X _ _ _ p hp μ o
  refine ⟨?_, fun h => ⟨o, h⟩⟩
  rintro ⟨a, ha⟩
  exact viaCenter hp a (f := fun _ => o) (g := id) continuous_const continuous_id
    (integrable_const _) ha

theorem lowerMoment : Spec.lowerMoment := by
  unfold Spec.lowerMoment
  intro X _ _ _ p q hq hqp μ h
  obtain ⟨o, ho⟩ := h
  have hq0 := zero_le_one.trans hq
  refine ⟨o, ((integrable_const (1 : ℝ)).add ho).mono_nonneg
    (((continuous_const.dist continuous_id).rpow_const fun _ => Or.inr hq0).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _) ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  change dist o x ^ q ≤ 1 + dist o x ^ p
  rcases le_total (dist o x) 1 with h | h
  · exact (Real.rpow_le_one dist_nonneg h hq0).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _))
  · exact (Real.rpow_le_rpow_of_exponent_le h hqp).trans (le_add_of_nonneg_left zero_le_one)

theorem couplingMoment : Spec.couplingMoment := by
  unfold Spec.couplingMoment
  intro X _ _ _ _ p hp μ ν hμ hν π hπ
  obtain ⟨o, ho⟩ := hμ
  have hn := (momentAtIff hp ν o).mp hν
  rw [← hπ.1, ProbabilityMeasure.toMeasure_map] at ho
  rw [← hπ.2, ProbabilityMeasure.toMeasure_map] at hn
  exact viaCenter hp o continuous_fst continuous_snd (ho.comp_measurable measurable_fst)
    (hn.comp_measurable measurable_snd)

theorem euclideanMomentIff : Spec.euclideanMomentIff := by
  unfold Spec.euclideanMomentIff
  intro n p hp μ
  simpa only [dist_zero_left] using momentAtIff hp μ 0

theorem euclideanCouplingMoment : Spec.euclideanCouplingMoment := by
  unfold Spec.euclideanCouplingMoment
  intro n p hp μ ν hm hn π hπ
  simpa only [dist_eq_norm] using couplingMoment hp hm hn hπ

theorem realMomentIff : Spec.realMomentIff := by
  unfold Spec.realMomentIff
  intro p hp μ
  simpa only [dist_zero_left, Real.norm_eq_abs] using momentAtIff hp μ 0

theorem realCouplingMoment : Spec.realCouplingMoment := by
  unfold Spec.realCouplingMoment
  intro p hp μ ν hm hn π hπ
  simpa only [Real.dist_eq] using couplingMoment hp hm hn hπ

end A056.OT
