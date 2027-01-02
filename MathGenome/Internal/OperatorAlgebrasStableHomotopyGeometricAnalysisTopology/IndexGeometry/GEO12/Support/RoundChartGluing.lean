import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RoundChartGluing
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Filter
namespace IndexGeometry.GEO12.Conformal.RoundChartGluing

theorem glue : Specs.IndexGeometry.GEO12.RoundChartGluing.glue := by
  intro n hn changeVar F F' h
  let : NeZero n := ⟨by omega⟩
  obtain ⟨_, hp, hi, hi', he⟩ := h
  have hq : Continuous (fun x : E n => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  have hs : MeasurableSet (S n) := (isClosed_le hq continuous_const).measurableSet
  -- The exterior pulls back to a measurable subset of the opposite chart.
  let T : Set (E n) := {x | 1 < (x ⬝ᵥ x)⁻¹}
  have ht : MeasurableSet T := measurableSet_lt measurable_const hq.measurable.inv
  have sub : T ⊆ S n := by
    intro x hx
    change 1 < (x ⬝ᵥ x)⁻¹ at hx
    change x ⬝ᵥ x ≤ 1
    exact le_of_not_gt fun hgt => (not_lt_of_ge (inv_le_one_of_one_le₀ hgt.le)) hx
  have tail :
      (fun x : E n => (x ⬝ᵥ x)⁻¹ ^ n *
        (S n)ᶜ.indicator F ((x ⬝ᵥ x)⁻¹ • x)) =ᵐ[volume] T.indicator F' := by
    filter_upwards [Measure.ae_ne volume 0] with x hx
    have hz : x ⬝ᵥ x ≠ 0 := mt dotProduct_self_eq_zero.mp hx
    have mem : (x ⬝ᵥ x)⁻¹ • x ∈ (S n)ᶜ ↔ x ∈ T := by
      simp only [S, T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hz, mul_one]
    by_cases hxt : x ∈ T
    · rw [Set.indicator_of_mem (mem.mpr hxt), Set.indicator_of_mem hxt, he x hx]
    · rw [Set.indicator_of_notMem (mt mem.mp hxt), Set.indicator_of_notMem hxt, mul_zero]
  obtain ⟨it, et⟩ := changeVar ((S n)ᶜ.indicator F)
  have outside : IntegrableOn F (S n)ᶜ volume :=
    (integrable_indicator_iff hs.compl).mp (it.mpr ((integrable_congr tail).mpr
      ((integrable_indicator_iff ht).mpr (hi'.mono_set sub))))
  have whole : Integrable F volume := by
    simpa only [Set.union_compl_self, integrableOn_univ] using hi.union outside
  have ae : (fun x : E n => (x ⬝ᵥ x)⁻¹ ^ n * F ((x ⬝ᵥ x)⁻¹ • x)) =ᵐ[volume] F' :=
    (Measure.ae_ne volume 0).mono he
  obtain ⟨i, e⟩ := changeVar F
  refine ⟨whole, (integrable_congr ae).mp (i.mp whole), e.trans (integral_congr_ae ae), ?_⟩
  rw [← integral_add_compl hs whole]
  apply add_le_add_right
  rw [← integral_indicator hs.compl, et, integral_congr_ae tail, integral_indicator ht]
  exact setIntegral_mono_set hi' (Eventually.of_forall hp) (Eventually.of_forall fun _ => @sub _)

theorem estimate : Specs.IndexGeometry.GEO12.RoundChartGluing.estimate := by
  intro n hn changeVar F F' H H' hf hh r C hr _ h₁ h₂
  have bound := (glue hn changeVar hf).2.2.2
  rw [← (glue hn changeVar hh).2.2.1] at h₂
  let a := ∫ x in S n, F x
  let b := ∫ x in S n, F' x
  have hm : 0 ≤ max a b := le_max_of_le_left (integral_nonneg hf.1)
  have large : max a b ^ r ≤ C * ∫ x, H x := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact h₂
    · rw [max_eq_left h]
      exact h₁
  have upper : (∫ x, F x) ≤ 2 * max a b := by
    rw [two_mul]
    exact bound.trans (add_le_add (le_max_left a b) (le_max_right a b))
  refine (Real.rpow_le_rpow (integral_nonneg hf.1) upper hr.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm, mul_assoc]
  exact mul_le_mul_of_nonneg_left large (Real.rpow_nonneg (by norm_num) _)

end IndexGeometry.GEO12.Conformal.RoundChartGluing
