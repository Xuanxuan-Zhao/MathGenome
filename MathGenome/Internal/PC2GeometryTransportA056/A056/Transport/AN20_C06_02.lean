import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTHamiltonJacobi

open MeasureTheory
open scoped BoundedContinuousFunction NNReal
namespace A056.OT

theorem hopfLaxTest : Spec.hopfLaxTest :=
  ⟨@hopfLax_zero, @hopfLax_of_pos, @hopfLax_bounds, @hopfLax_add,
    @hopfLax_spatial, @hopfLax_temporal, @hopfLax_equation⟩

variable {n : ℕ} {r : ℝ} {L : ℝ≥0}

private theorem lowerBound (f : E n →ᵇ ℝ) : BddBelow (Set.range ⇑f) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm x))).1

private theorem integrableQ (ν : ProbabilityMeasure (E n)) (f : E n →ᵇ ℝ)
    (hl : LipschitzWith L f) (hr : 0 < r) :
    Integrable (hopfLax r f) (ν : Measure (E n)) := by
  have hb := lowerBound f
  refine (integrable_const ‖f‖).mono'
    (hopfLax_spatial hb hl hr.le).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨z, hz⟩ := hopfLax_attained hb hl.continuous hr x
  have bound (y : E n) : |f y| ≤ ‖f‖ := by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm y
  refine ⟨?_, (hopfLax_bounds hb hr.le x).2.trans (abs_le.mp (bound x)).2⟩
  rw [hz]
  exact (abs_le.mp (bound z)).1.trans (le_add_of_nonneg_right (by positivity))

private theorem cost_two (z x : E n) :
    powerCost 2 (z, x) = ((‖x - z‖ ^ 2 : ℝ) : EReal) := by
  simp only [powerCost, Real.rpow_two, dist_comm z x, dist_eq_norm]

theorem quadraticDual : Spec.quadraticDual := by
  intro n μ ν r hr
  have hd : 0 < 2 * r := by positivity
  have he := wp_rpow μ ν
  rw [Real.rpow_two] at he
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, 0, 0, LipschitzWith.of_dist_le_mul (by intros; simp), rfl⟩
  · rintro _ ⟨f, L, hl, rfl⟩
    have hf := lowerBound f
    have hq := integrableQ ν.law f hl hr
    have feasible : DualFeasible (powerCost 2)
        (fun z => -(2*r) * f z) (fun x => (2*r) * hopfLax r f x) := by
      intro z x
      rw [cost_two, EReal.coe_le_coe_iff]
      have h := (le_div_iff₀ hd).mp
        (sub_le_iff_le_add'.mpr (hopfLax_le_cost hf hr x z))
      linarith
    have h : (dualObjective μ.law ν.law (fun z => -(2*r) * f z)
        (fun x => (2*r) * hopfLax r f x) : EReal) ≤ kantorovich (powerCost 2) μ.law ν.law :=
      le_iInf fun π => le_iInf fun hp => dualObjective_le_planCost hp
        ((f.integrable _).const_mul _) (hq.const_mul _) feasible
    rw [← he, EReal.coe_le_coe_iff, dualObjective, integral_const_mul, integral_const_mul] at h
    apply (le_div_iff₀ hd).mpr
    linarith
  · intro w hw
    have hcost : LowerSemicontinuous (powerCost 2 : E n × E n → EReal) :=
      (continuous_coe_real_ereal.comp
        ((continuous_fst.dist continuous_snd).rpow_const
          (p := (2 : ℝ)) fun _ => Or.inr (by norm_num))).lowerSemicontinuous
    have hw' : ((w * (2*r) : ℝ) : EReal) < kantorovich (powerCost 2) μ.law ν.law := by
      rw [← he, EReal.coe_lt_coe_iff]
      exact (lt_div_iff₀ hd).mp hw
    obtain ⟨u, v, K, huv, hu, _, hobj⟩ :=
      (kantorovichDuality μ.law ν.law (b := 0) hcost
        (fun _ => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _))).2 _ hw'
    let c := -(2*r)⁻¹
    let f : E n →ᵇ ℝ := c • u
    have hl : LipschitzWith (‖c‖₊ * K) f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (c • u x) (c • u y) ≤ _
      rw [dist_smul₀, NNReal.coe_mul, coe_nnnorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) (norm_nonneg _)
    refine ⟨_, ⟨f, _, hl, rfl⟩, ?_⟩
    have hscale (z : E n) : (2*r) * f z = -u z := by
      change (2*r) * (-(2*r)⁻¹ * u z) = _
      field_simp
    have hv (x : E n) : v x ≤ (2*r) * hopfLax r f x := by
      apply (div_le_iff₀' hd).mp
      apply le_hopfLax (lowerBound f) hr
      intro z
      have h := huv z x
      rw [cost_two, EReal.coe_le_coe_iff] at h
      apply (div_le_iff₀' hd).mpr
      rw [mul_add, mul_div_cancel₀ _ hd.ne', hscale]
      linarith
    have hi := MeasureTheory.integral_mono (v.integrable _)
      ((integrableQ ν.law f hl hr).const_mul (2*r)) hv
    rw [integral_const_mul] at hi
    have hiu : (2*r) * (∫ z, f z ∂(μ.law : Measure (E n))) =
        -(∫ z, u z ∂(μ.law : Measure (E n))) := by
      rw [← integral_const_mul, ← integral_neg]
      simp_rw [hscale]
    unfold dualObjective at hobj
    apply (mul_lt_mul_iff_right₀ hd).mp
    linarith

end A056.OT
