import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GApplications
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SupportApplication

namespace ArithmeticShiftLaws.GApplications

open LocalUniformity.Eisenstein ComplexShiftLimits.Companion GApplicationsSpec
open ColumnSupportSpec (windowColumns)
open FirstPoissonGroupedSpec (columnPoint columnScale columnFactorValue dualImage)
open SecondPoissonSpec (q multiplier)

noncomputable section

private theorem testSum_toFinset {ι : Type} (S : Set (Ideal Integer)) (point : NonzeroIdeal → ℝ)
    (a b : ℝ) (finite : (windowColumns S point a b).Finite)
    (p : ι → NonzeroIdeal → ℂ) (V : ℝ → ℂ) (i : ι) :
    testSum S point a b (p i) V =
      SeparationSpec.columnSum finite.toFinset p point V i := by
  unfold testSum SeparationSpec.columnSum
  rw [finsum_set_coe_eq_finsum_mem (f := fun n => p i n * V (point n)),
    finsum_mem_eq_finite_toFinset_sum _ finite]

private theorem firstEstimate_of_upstream {I : CompactRatios} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} {g : SchwartzMap ℂ ℂ} {m : ℕ} {K : ℝ}
    (estimate : SupportApplicationSpec.firstEstimate I S M hm g m K) :
    firstEstimate I S M hm g m K := by
  classical
  intro ξ W B H L ι rows C t d f h weight T hH hL hW hB hWb hw hT htests
  let point i := columnPoint L (C i, t i)
  let p i := columnFactorValue ξ (C i) (t i) (d i) (dualImage (f i, h i))
  have norm_pos (n : NonzeroIdeal) : 0 < (idealNorm n : ℝ) := by
    exact_mod_cast ZCount.ideal_norm_pos n
  have finite (i : ι) : (windowColumns S (point i) (I.lower / 2) (2 * I.upper)).Finite := by
    have scale_pos : 0 < columnScale L (C i) (t i) :=
      div_pos hL (mul_pos (norm_pos (C i)) (norm_pos (t i)))
    exact SupportApplication.finite_columns S _ _ _ scale_pos
  refine estimate ξ W B H L rows C t d f h weight T hH hL hW.1 hW.2 hB hWb hw
    (fun i => (finite i).toFinset) (fun i _ => (finite i).coe_toFinset) hT ?_
  intro V hV hsV hVb
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (htests V hV hsV hVb)
  intro i _
  rw [testSum_toFinset S (point i) _ _ (finite i) p V i]

private theorem secondEstimate_of_upstream {I : CompactRatios} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} {g : SchwartzMap ℂ ℂ} {m : ℕ} {K : ℝ}
    (estimate : SupportApplicationSpec.secondEstimate I S M hm g m K) :
    secondEstimate I S M hm g m K := by
  classical
  intro ξ U B cI totalScale F H L X ι rows r f' k weight T
    hcI htotal hF hH hL hX hU hsU hB hUb hw hT
  dsimp only
  intro hscale htests
  let point n := q n / X
  let p i := multiplier ξ (r i) (f' i) (k i)
  have finite := SupportApplication.finite_columns S (I.lower / 16) (4 * I.upper) X hX
  refine estimate ξ U B cI totalScale F H L X rows r f' k weight T
    hcI htotal hF hH hL hX hU hsU hB hUb hw hscale finite.toFinset finite.coe_toFinset hT ?_
  intro V hV hsV hVb
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (htests V hV hsV hVb)
  intro i _
  rw [testSum_toFinset S point _ _ finite p V i]

/-- The separation constants are uniform in the rows and in the characters of the
given modulus. The upstream estimates bound the row-dependent Fourier coefficients
uniformly before applying Cauchy–Schwarz. -/
theorem applicationsForModulus : applicationsForModulusStatement := by
  intro I moduli S M hm hS hM
  obtain ⟨finite, estimates⟩ := SupportApplication.estimates I moduli S M hm hS hM
  refine ⟨finite, ?_, SupportApplication.shorter_energy I moduli S M hm hS hM⟩
  intro Φ g CΦ hΦ m
  obtain ⟨K₁, K₂, hK₁, hK₂, first, second⟩ := estimates Φ g CΦ hΦ m
  exact ⟨K₁, K₂, hK₁, hK₂, firstEstimate_of_upstream first, secondEstimate_of_upstream second⟩

theorem fixedModulusApplications : fixedModulusApplicationsStatement := by
  intro moduli S hS
  obtain ⟨M, hm, hM, _⟩ := ColumnSupport.fixed_character_family moduli S hS
  exact ⟨M, hm, hM, fun I => applicationsForModulus I moduli S M hm hS hM⟩

end

end ArithmeticShiftLaws.GApplications
