import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingToL1
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.CodingToL1

open CodingModelSpec (PrefixModel uniformPrefix)
open CodingObservableSpec (Observable word)
open CodingCodeSpec
open CodingToL1Spec

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

private theorem map_residue (t : CodingModelSpec.Cutoff) :
    Measure.map P.z (P.M t) = ProfiniteInt.haar := by
  have huniv : uniformPrefix t Set.univ = 1 := by
    have h := congrArg (fun ν : Measure (ℝ × ProfiniteInt) => ν Set.univ)
      (P.joint_law t)
    have hmeas : Measurable (fun x => (P.u x, P.z x)) :=
      P.measurable_u.prodMk P.measurable_z
    let : IsProbabilityMeasure (P.M t) := P.probability t
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := P.M t), ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := ProfiniteInt.haar), mul_one] at h
    exact h.symm
  let : IsProbabilityMeasure (uniformPrefix t) := ⟨huniv⟩
  calc
    Measure.map P.z (P.M t) =
        Measure.map Prod.snd (Measure.map (fun x => (P.u x, P.z x)) (P.M t)) :=
      (Measure.map_map measurable_snd (P.measurable_u.prodMk P.measurable_z)).symm
    _ = ProfiniteInt.haar := by
      rw [P.joint_law t]
      exact (measurePreserving_snd (μ := uniformPrefix t) (ν := ProfiniteInt.haar)).map_eq

private theorem integral_shifted_weight (D : Block P N) (i : Fin (N : ℕ)) :
    (∫ x, blockWeight D (P.z x + (i.val : ProfiniteInt)) ∂P.M D.T) = cutoffMass D := by
  let c : ProfiniteInt := i.val
  have hmap : Measure.map (fun x => P.z x + c) (P.M D.T) = ProfiniteInt.haar := by
    have hc : Measurable (fun z : ProfiniteInt => c + z) :=
      measurable_const.add measurable_id
    simp only [add_comm _ c]
    rw [← ProfiniteInt.haar_translation c, ← map_residue (P := P) D.T,
      Measure.map_map hc P.measurable_z]
    rfl
  have hw : Measurable (blockWeight D) := CodingWeight.measurable_weight D.law D.w₀
  have hm : Measurable (fun x => P.z x + c) := P.measurable_z.add measurable_const
  change (∫ x, blockWeight D (P.z x + c) ∂P.M D.T) = cutoffMass D
  rw [← integral_map hm.aemeasurable hw.aestronglyMeasurable, hmap]
  exact (CodingBounds.integral_weight D.law D.w₀).1

private theorem error_zero_le_one (D : Block P N) (O : Observable P) :
    error D O 0 ≤ 1 := by
  have h (i : Fin (N : ℕ)) :
      Integrable (fun x => blockWeight D (P.z x + (i.val : ProfiniteInt))) (P.M D.T) := by
    simpa only [pow_zero, mul_one] using CodingCode.integrable_weighted_letter_error D O 0 i
  unfold error CodingModelSpec.PrefixData.expectation
  simp only [pow_zero, mul_one]
  rw [integral_div, integral_finsetSum _ (fun i _ => h i)]
  simp_rw [integral_shifted_weight D]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀]
  · exact (CodingBounds.integral_weight D.law D.w₀).2
  · exact Nat.cast_ne_zero.mpr N.ne_zero

theorem absoluteError_le_sqrt : errorBoundStatement := by
  intro Ω _ P N O D
  let F (r : ℕ) (x : Ω) :=
    (∑ i : Fin (N : ℕ), blockWeight D (P.z x + (i.val : ProfiniteInt)) *
      |word O (N : ℕ) x i - D.B x i| ^ r) / ((N : ℕ) : ℝ)
  have hF (r : ℕ) : Integrable (F r) (P.M D.T) := CodingCode.integrable_error D O r
  let a := absoluteError D O
  have havg : 2 * a * a ≤ error D O 2 + a ^ 2 * error D O 0 := by
    have h := integral_mono ((hF 1).const_mul (2 * a))
      ((hF 2).add ((hF 0).const_mul (a ^ 2))) (fun x => show
        2 * a * F 1 x ≤ F 2 x + a ^ 2 * F 0 x from by
          simp only [F, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
          simp only [pow_one, pow_zero, mul_one]
          have hsq := mul_nonneg (CodingCode.weight_nonneg D (P.z x + (i.val : ProfiniteInt)))
            (sq_nonneg (|word O (N : ℕ) x i - D.B x i| - a))
          apply sub_nonneg.mp
          convert hsq using 1
          ring)
    change (∫ x, 2 * a * F 1 x ∂P.M D.T) ≤
      ∫ x, F 2 x + a ^ 2 * F 0 x ∂P.M D.T at h
    rw [integral_add (hF 2) ((hF 0).const_mul _), integral_const_mul, integral_const_mul] at h
    exact h
  apply Real.le_sqrt_of_sq_le
  have hm := mul_le_mul_of_nonneg_left (error_zero_le_one D O) (sq_nonneg a)
  nlinarith only [havg, hm]

theorem absoluteCode_of_squaredCode : conversionStatement := by
  intro Ω _ P length O D κ h
  obtain ⟨hκ, hdata, hsaving, herror⟩ := h
  refine ⟨lt_min hκ (by norm_num), (min_le_right κ (1 / 2)).trans_lt (by norm_num),
    hdata, ?_, ?_⟩
  · intro j
    exact (hsaving j).trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (length j).property) (neg_le_neg (min_le_left _ _)))
  · have hsqrt : Tendsto (fun j => Real.sqrt (error (D j) O 2)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using herror.sqrt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun j => CodingCode.error_nonneg (D j) O 1)
      (fun j => absoluteError_le_sqrt O (D j))

end OrdinaryV89.CodingToL1
