import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTLipMax

open MeasureTheory
open scoped BoundedContinuousFunction
namespace A056.OT

variable {X : Type*} [MetricSpace X] [Nonempty X]

private lemma singlePotential (f g : X →ᵇ ℝ) (hfg : DualFeasible (powerCost 1) f g) :
    ∃ h : X → ℝ, LipschitzWith 1 h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧
      (∀ x, f x ≤ h x) ∧ ∀ x, g x ≤ -h x := by
  let d := fun x y : X => dist x y - g y
  let h := fun x => ⨅ y, d x y
  have low (x y) : f x ≤ d x y := by
    apply le_sub_iff_add_le.mpr
    simpa only [Real.rpow_one] using EReal.coe_le_coe_iff.mp (hfg x y)
  have hf (x) : f x ≤ h x := le_ciInf (low x)
  have up (x y) : h x ≤ dist x y - g y := by
    have hb : BddBelow (Set.range (d x)) := by
      refine ⟨f x, ?_⟩
      rintro _ ⟨z,rfl⟩
      exact low x z
    exact ciInf_le hb y
  have hg (x) : g x ≤ -h x := by
    have := up x x
    rw [dist_self] at this
    linarith
  have side (x z) : h x - h z ≤ dist x z := by
    rw [sub_le_comm]
    apply le_ciInf
    intro y
    unfold d
    linarith [up x y, dist_triangle x z y]
  refine ⟨h, LipschitzWith.of_dist_le_mul fun x z => ?_, ⟨max ‖f‖ ‖g‖, fun x => ?_⟩, hf, hg⟩
  · simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    have rev := side z x
    rw [dist_comm z x] at rev
    exact abs_le.mpr ⟨by linarith, side x z⟩
  · apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((f.neg_norm_le_apply x).trans (hf x))
    · exact le_trans (by linarith [g.neg_norm_le_apply x, hg x] : h x ≤ ‖g‖) (le_max_right _ _)

theorem kantorovichRubinstein : Spec.kantorovichRubinstein := by
  intro X _ _ _ _ _ _ μ ν
  let J := fun h : X → ℝ =>
    (∫ x, h x ∂(μ.law : Measure X)) - (∫ x, h x ∂(ν.law : Measure X))
  have cost : (Wp μ ν : EReal) = kantorovich (powerCost 1) μ.law ν.law := by
    simpa only [Real.rpow_one] using wp_rpow μ ν
  have upper (h : X → ℝ) (hh : LipschitzWith 1 h) : J h ≤ Wp μ ν := by
    have feas : DualFeasible (powerCost 1) h (fun x => -h x) := by
      intro x y
      have hd : |h x - h y| ≤ dist x y := by
        simpa [Real.dist_eq] using hh.dist_le_mul x y
      apply EReal.coe_le_coe_iff.mpr
      rw [Real.rpow_one, ← sub_eq_add_neg]
      exact (le_abs_self _).trans hd
    apply EReal.coe_le_coe_iff.mp
    rw [cost]
    have eq : J h = dualObjective μ.law ν.law h (fun x => -h x) := by
      unfold dualObjective J
      rw [integral_neg, sub_eq_add_neg]
    rw [eq]
    exact le_iInf fun π => le_iInf fun hp => dualObjective_le_planCost hp
      (integrableUnitLip μ hh) (integrableUnitLip ν hh).neg feas
  have approx (r : ℝ) (hr : r < Wp μ ν) :
      ∃ h : X → ℝ, LipschitzWith 1 h ∧ (∃ C : ℝ, ∀ x, |h x| ≤ C) ∧ r < J h := by
    have hc : LowerSemicontinuous (powerCost (X := X) 1) := by
      exact (continuous_coe_real_ereal.comp
        ((continuous_fst.dist continuous_snd).rpow_const
          (p := (1 : ℝ)) fun _ => Or.inr zero_le_one)).lowerSemicontinuous
    have hb (z : X × X) : ((0 : ℝ) : EReal) ≤ powerCost 1 z :=
      EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _)
    obtain ⟨f,g,_,hfg,_,_,hlt⟩ := (kantorovichDuality μ.law ν.law hc hb).2 r
      (cost ▸ EReal.coe_lt_coe_iff.mpr hr)
    obtain ⟨h,hh,hbnd,hf,hg⟩ := singlePotential f g hfg
    refine ⟨h,hh,hbnd,hlt.trans_le ?_⟩
    have a := MeasureTheory.integral_mono (f.integrable (μ.law : Measure X))
      (integrableUnitLip μ hh) hf
    have b := MeasureTheory.integral_mono (g.integrable (ν.law : Measure X))
      (integrableUnitLip ν hh).neg hg
    unfold J dualObjective
    rw [sub_eq_add_neg, ← integral_neg]
    exact add_le_add a b
  obtain ⟨h,hh,hm⟩ := lipMax μ ν
  have he : J h = Wp μ ν := by
    refine le_antisymm (upper h hh) (le_of_not_gt fun lt => ?_)
    obtain ⟨g,hg,_,gt⟩ := approx _ lt
    exact gt.not_ge (hm g hg)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,h,hh,he⟩
  · rintro _ ⟨g,hg,rfl⟩
    exact upper g hg
  · exact fun _ hu => hu ⟨h,hh,he⟩
  · rintro _ ⟨g,hg,_,rfl⟩
    exact upper g hg
  · intro r hu
    apply le_of_not_gt
    intro lt
    obtain ⟨g,hg,b,gt⟩ := approx r lt
    exact gt.not_ge (hu ⟨g,hg,b,rfl⟩)

end A056.OT
