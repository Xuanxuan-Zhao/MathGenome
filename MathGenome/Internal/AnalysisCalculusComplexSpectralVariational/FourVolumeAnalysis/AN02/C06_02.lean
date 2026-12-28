import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_02
import MathGenome.Internal.MultivariableAnalysis.D04.C05.SecondOrderTests

open Set D04 D04.SecondOrder

namespace FourVolumeAnalysis.AN02

theorem secondOrder_minimum : Specs.FourVolumeAnalysis.AN02.secondOrder_minimum :=
  D04.secondOrder_minimum

theorem secondOrder_maximum : Specs.FourVolumeAnalysis.AN02.secondOrder_maximum :=
  D04.secondOrder_maximum

theorem secondOrder_positive : Specs.FourVolumeAnalysis.AN02.secondOrder_positive :=
  D04.secondOrder_positive

theorem secondOrder_negative : Specs.FourVolumeAnalysis.AN02.secondOrder_negative :=
  D04.secondOrder_negative

theorem secondOrder_indefinite : Specs.FourVolumeAnalysis.AN02.secondOrder_indefinite :=
  D04.secondOrder_indefinite

theorem secondOrder_dimension_zero : Specs.FourVolumeAnalysis.AN02.secondOrder_dimension_zero :=
  D04.secondOrder_dimension_zero

theorem zeroHessian_coordinate_examples :
    Specs.FourVolumeAnalysis.AN02.zeroHessian_coordinate_examples := by
  intro n i
  let f : E n → ℝ := fun x => (x i)^4
  let k : E n → ℝ := fun x => (x i)^3
  have hc := coordinatePower_contDiff i 4
  have df : fderiv ℝ f 0 = 0 := by
    unfold f
    rw [coordinatePower_fderiv]
    norm_num
  have dk : fderiv ℝ k 0 = 0 := by
    unfold k
    rw [coordinatePower_fderiv]
    norm_num
  have dg : fderiv ℝ (-f) 0 = 0 := by rw [fderiv_neg, df, neg_zero]
  have hf : hessian f 0 = 0 := by
    ext r s
    unfold f
    rw [coordinatePower_hessian]
    norm_num
  have hk : hessian k 0 = 0 := by
    ext r s
    unfold k
    rw [coordinatePower_hessian]
    norm_num
  have hg : hessian (-f) 0 = 0 := by rw [hessian_neg f hc, hf, neg_zero]
  have hmin : ∀ x, f 0 ≤ f x := by
    intro x
    simpa [f] using pow_nonneg (sq_nonneg (x i)) 2 |>.trans_eq (pow_mul (x i) 2 2).symm
  have rises (r : ℝ) (hr : 0 < r) : ∃ x, ‖x - 0‖ < r ∧ f 0 < f x := by
    refine ⟨(r/2) • standardBasis n i, ?_, ?_⟩
    · rw [sub_zero, norm_axis, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · simpa [f, PiLp.smul_apply, standardBasis_apply] using pow_pos (half_pos hr) 4
  refine ⟨twice_of_contDiff _ hc 0, twice_of_contDiff _ hc.neg 0,
    twice_of_contDiff _ (coordinatePower_contDiff i 3) 0, df, dg, dk, hf, hg, hk,
    ⟨mem_univ _, 1, one_pos, fun x _ _ => hmin x⟩, ?_,
    ⟨mem_univ _, 1, one_pos, fun x _ _ => neg_le_neg (hmin x)⟩, ?_,
    mem_univ _, fun r hr => ?_⟩
  · rintro ⟨_, r, hr, h⟩
    obtain ⟨x, hx, hlt⟩ := rises r hr
    exact hlt.not_ge (h x (mem_univ _) hx)
  · rintro ⟨_, r, hr, h⟩
    obtain ⟨x, hx, hlt⟩ := rises r hr
    exact (neg_lt_neg hlt).not_ge (h x (mem_univ _) hx)
  · have hb : |r/2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
    refine ⟨⟨(r/2) • standardBasis n i, mem_univ _, ?_, ?_⟩,
      ⟨(-(r/2)) • standardBasis n i, mem_univ _, ?_, ?_⟩⟩
    · rwa [sub_zero, norm_axis]
    · simpa [PiLp.smul_apply, standardBasis_apply] using pow_pos (half_pos hr) 3
    · rwa [sub_zero, norm_axis, abs_neg]
    · simpa [PiLp.smul_apply, standardBasis_apply, Odd.neg_pow (by decide : Odd 3)]
        using neg_neg_of_pos (pow_pos (half_pos hr) 3)

end FourVolumeAnalysis.AN02
