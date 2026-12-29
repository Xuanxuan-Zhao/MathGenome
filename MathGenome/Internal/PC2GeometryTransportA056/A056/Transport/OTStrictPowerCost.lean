import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStrictPowerCost
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_01
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set
namespace A056.OT

private lemma power_cont {p : ℝ} (hp : 1 < p) :
    Continuous (fun z : ℝ × ℝ => dist z.1 z.2 ^ p) :=
  (continuous_fst.dist continuous_snd).rpow_const fun _ => Or.inr (zero_le_one.trans hp.le)

theorem exists_strictPowerOptimal : Spec.exists_strictPowerOptimal := by
  intro p hp μ ν
  exact exists_optimalPlan μ.law ν.law
    (continuous_coe_real_ereal.comp (power_cont hp)).lowerSemicontinuous
    (b := 0) (fun z => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _))

private lemma strict_abs_power {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun t : ℝ => |t| ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [smul_eq_mul]
  have h := abs_add_le (a*x) (b*y)
  rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb] at h
  by_cases e : |x| = |y|
  · have en := (abs_eq_abs.mp e).resolve_left hxy
    rw [en, abs_neg, ← add_mul, hab, one_mul, mul_neg, ← neg_mul, ← add_mul, abs_mul]
    have hy : 0 < |y| := abs_pos.mpr (by intro he; apply hxy; rw [en, he, neg_zero])
    apply Real.rpow_lt_rpow (by positivity) _ (by linarith)
    exact mul_lt_of_lt_one_left hy (abs_lt.mpr ⟨by linarith, by linarith⟩)
  · exact (Real.rpow_le_rpow (abs_nonneg _) h (by linarith : 0 ≤ p)).trans_lt
      ((strictConvexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) e ha hb hab)


private lemma swap_lt {p x y u v : ℝ} (hp : 1 < p) (hx : x < u) (hy : v < y) :
    |x-v| ^ p + |u-y| ^ p < |x-y| ^ p + |u-v| ^ p := by
  let d := u - x + (y - v)
  have hd : 0 < d := by unfold d; linarith
  let a := (u - x) / d
  let b := (y - v) / d
  have ha : 0 < a := div_pos (sub_pos.mpr hx) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hy) hd
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div]
    exact div_self hd.ne'
  have e : x-y ≠ u-v := by linarith
  have h := (strict_abs_power hp).2 (mem_univ _) (mem_univ _) e ha hb hab
  have k := (strict_abs_power hp).2 (mem_univ _) (mem_univ _) e hb ha (by linarith)
  simp only [smul_eq_mul] at h k
  have h₁ : a*(x-y) + b*(u-v) = x-v := by
    unfold a b
    field_simp
    unfold d
    ring
  have h₂ : b*(x-y) + a*(u-v) = u-y := by
    unfold a b
    field_simp
    unfold d
    ring
  rw [h₁] at h
  rw [h₂] at k
  linarith [congrArg (fun t : ℝ => t * (|x-y| ^ p + |u-v| ^ p)) hab]

theorem strictPower_support : Spec.strictPower_support := by
  intro p hp μ ν π hπ z hz w hw hx
  have hi := couplingMoment hp.le μ.property ν.property hπ.1
  have ht : planCost (powerCost p) π ≠ ⊤ :=
    (integral_real hi).trans_ne (EReal.coe_ne_top _)
  have hcy := optimalSupportCycles μ.law ν.law π (power_cont hp)
    (b := 0) (fun _ => Real.rpow_nonneg dist_nonneg _) hπ ht
  have h := hcy 1 ![z,w] (by intro i; fin_cases i <;> assumption)
  let c := fun z : ℝ × ℝ => ((dist z.1 z.2 ^ p : ℝ) : EReal)
  let t : Fin 2 → ℝ × ℝ := ![z,w]
  have hh : c z + c w ≤ c (z.1,w.2) + c (w.1,z.2) :=
    (Fin.sum_univ_two (fun i => c (t i))).symm.le.trans
      (h.trans (Fin.sum_univ_two (fun i => c ((t i).1, (t (finRotate 2 i)).2))).le)
  simp only [c, Real.dist_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  exact le_of_not_gt fun hy => (swap_lt hp hx hy).not_ge hh

theorem strictPower_joint_cdf : Spec.strictPower_joint_cdf := by
  intro p hp μ ν π hπ x y
  have hs : ∀ᵐ z ∂(π : Measure (ℝ × ℝ)), z ∈ (π : Measure (ℝ × ℝ)).support :=
    Measure.support_mem_ae
  unfold Transport.cdf
  rw [ENNReal.ofReal_min, ofReal_measureReal, ofReal_measureReal, ← hπ.1.1, ← hπ.1.2,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_fst measurableSet_Iic,
    Measure.map_apply measurable_snd measurableSet_Iic]
  refine le_antisymm (le_min (measure_mono fun z hz => hz.1)
    (measure_mono fun z hz => hz.2)) ?_
  by_cases h : ∃ z ∈ (π : Measure (ℝ × ℝ)).support, z.1 ≤ x ∧ y < z.2
  · obtain ⟨z,hz,hx,hy⟩ := h
    refine (min_le_right _ _).trans (measure_mono_ae ?_)
    filter_upwards [hs] with w hw
    intro hwy
    refine ⟨?_, hwy⟩
    exact le_of_not_gt fun hgt =>
      hy.not_ge ((strictPower_support hp μ ν π hπ z hz w hw (hx.trans_lt hgt)).trans hwy)
  · refine (min_le_left _ _).trans (measure_mono_ae ?_)
    filter_upwards [hs] with z hz
    intro hx
    exact ⟨hx, le_of_not_gt fun hy => h ⟨z, hz, hx, hy⟩⟩

end A056.OT
