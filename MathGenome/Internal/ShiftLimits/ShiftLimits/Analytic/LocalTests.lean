import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.LocalTests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel

open MeasureTheory Set LocalUniformity

namespace ShiftLimits.LocalTests

noncomputable section

universe u v

theorem rationalPolynomialsCountable : Spec.rationalPolynomialsCountable.{u,v} := by
  classical
  intro N k d M B
  let code (g : {g : M.AdaptedPolynomial // SelSpec.RationalPolynomial B g})
      (i : Fin (k + 1)) (j : Fin d) : ℚ := Classical.choose (g.property i j)
  apply Function.Injective.countable (f := code)
  intro g h heq
  apply Subtype.ext
  have hcoeff : g.val.coefficient = h.val.coefficient := by
    funext i
    apply B.basis.repr.injective
    ext j
    have hcode : code g i j = code h i j :=
      congrFun (congrFun heq i) j
    exact (Classical.choose_spec (g.property i j)).symm.trans
      ((congrArg (fun q : ℚ => (q : ℝ)) hcode).trans (Classical.choose_spec (h.property i j)))
  rcases g with ⟨⟨g, hg⟩, _⟩
  rcases h with ⟨⟨h, hh⟩, _⟩
  exact (FilteredLieGroup.AdaptedPolynomial.mk.injEq g hg h hh).mpr hcoeff

theorem localUniformityFormula : Spec.localUniformityFormula.{u,v} := by
  intro N k M F f X H hH hHX
  unfold AtomSpec.localUniformity
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  unfold AtomSpec.localCorrelation
  apply iSup_congr
  intro g
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro n hn
  have hx0 : 0 ≤ x := (hH.le.trans hHX).trans hx.1
  have hn' : x < (n : ℝ) := Int.floor_lt.mp (Finset.mem_Ioc.mp hn).1
  simp only [zeroExtend, ite_eq_left (Int.cast_pos.mp (hx0.trans_lt hn')),
    AtomSpec.nilsequence, FilteredLieGroup.AdaptedPolynomial.eval]

private theorem norm_sum_le_window {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (f : ArithmeticSequence) (J : Finset ℤ) (g : M.AdaptedPolynomial) :
    ‖∑ n ∈ J, zeroExtend f n * AtomSpec.nilsequence F g n‖ ≤
      ∑ n ∈ J, ‖zeroExtend f n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hF _)

theorem rationalCorrelation : Spec.rationalCorrelation.{u,v} := by
  classical
  intro N k d M B F f hF x H
  let I : ShortInterval := ⟨x, H⟩
  let R := {g : M.AdaptedPolynomial // SelSpec.RationalPolynomial B g}
  let score (g : M.AdaptedPolynomial) :=
    ‖∑ n ∈ I.integers, zeroExtend f n * AtomSpec.nilsequence F g n‖
  let p₀ : M.AdaptedPolynomial := ⟨fun _ => 0, fun i => by
    obtain ⟨j, _, hj⟩ := B.adapted_tail i
    change 0 ∈ M.lieLayer i
    rw [hj]
    exact Submodule.zero_mem _⟩
  let : Nonempty R := ⟨⟨p₀, fun i j => ⟨0, by simp [p₀]⟩⟩⟩
  have hBound : BddAbove (range score) := by
    refine ⟨∑ n ∈ I.integers, ‖zeroExtend f n‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact norm_sum_le_window F hF.2.2 f I.integers g
  have hBoundR : BddAbove (range fun g : R => score g.val) :=
    hBound.mono (by rintro _ ⟨g, rfl⟩; exact mem_range_self g.val)
  let S := ⨆ g : R, score g.val
  have hS : 0 ≤ S := Real.iSup_nonneg (fun g : R => norm_nonneg _)
  let pairing (a : IntervalSample I) := ‖∑ n : I.integers, zeroExtend f n * a n‖
  have hContinuous : Continuous pairing :=
    (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_apply n)).norm
  have hPair (c : ℂ) (g : M.AdaptedPolynomial) :
      pairing (sampleOn I fun n => c * AtomSpec.nilsequence F g n) = ‖c‖ * score g := by
    change ‖∑ n : I.integers, zeroExtend f n * (c * AtomSpec.nilsequence F g n)‖ = _
    simp_rw [← mul_left_comm c (zeroExtend f _)]
    rw [← Finset.mul_sum, norm_mul]
    congr 1
    exact congrArg norm (Finset.sum_coe_sort I.integers
      (fun n => zeroExtend f n * AtomSpec.nilsequence F g n))
  have hRational : SelSpec.rationalAtoms B F I ⊆ pairing ⁻¹' Iic S := by
    rintro a (ha | ⟨c, g, hc, hg, rfl⟩)
    · have : a = 0 := ha
      subst a
      simpa [pairing] using hS
    · change pairing _ ≤ S
      rw [hPair]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hc.1)).trans
        (le_ciSup hBoundR (⟨g, hg⟩ : R))
  have hClosed := closure_minimal hRational (isClosed_Iic.preimage hContinuous)
  rw [(Sel.rationalAtomsDense B F I hF.2.1).2] at hClosed
  change (⨆ g, score g) = S
  apply le_antisymm
  · refine Real.iSup_le (fun g => ?_) hS
    have hAtom : sampleOn I (fun n => (1 : ℂ) * AtomSpec.nilsequence F g n) ∈
        AtomSpec.atomSet F I := Or.inr ⟨1, g, by simp, rfl⟩
    have h : pairing (sampleOn I (fun n => (1 : ℂ) * AtomSpec.nilsequence F g n)) ≤ S :=
      hClosed (subset_closure hAtom)
    rw [hPair, norm_one, one_mul] at h
    exact h
  · exact ciSup_le fun g : R => le_ciSup hBound g.val

theorem correlationMeasurable : Spec.correlationMeasurable.{u,v} := by
  intro N k M F f H
  let eval (J : Finset ℤ) :=
    ⨆ g : M.AdaptedPolynomial, ‖∑ n ∈ J, zeroExtend f n * AtomSpec.nilsequence F g n‖
  have hwindow : Measurable (fun x : ℝ => (ShortInterval.mk x H).integers) :=
    (measurable_pi_apply ()).comp
      (Sel.measurableWindows (fun x (_ : Unit) => ⟨x, H⟩)
        (fun _ => measurable_id) (fun _ => measurable_const))
  exact (measurable_of_countable eval).comp hwindow

theorem correlationIntegrable : Spec.correlationIntegrable.{u,v} := by
  intro N k M F f hF X H _ _
  let J := Finset.Ioc ⌊X⌋ ⌊2 * X + H⌋
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (correlationMeasurable F f H).aestronglyMeasurable (∑ n ∈ J, ‖zeroExtend f n‖) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [] with x hx
  have hsub : (ShortInterval.mk x H).integers ⊆ J :=
    Finset.Ioc_subset_Ioc (Int.floor_mono hx.1) (Int.floor_mono (add_le_add_left hx.2 H))
  unfold AtomSpec.localCorrelation
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
  refine Real.iSup_le (fun g => (norm_sum_le_window F hF f _ g).trans ?_) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => norm_nonneg _)
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _

end

end ShiftLimits.LocalTests
