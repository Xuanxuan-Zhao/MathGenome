import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskAdmissibility
import Mathlib.Topology.Order.IsLUB

open MeasureTheory
open scoped BigOperators NNReal

namespace ComplexShiftLimits
noncomputable section

abbrev maskComparisonDegree := MaskAdmissibilitySpec.maskComparisonDegree
abbrev maskTopAtDegree := MaskAdmissibilitySpec.maskTopAtDegree
abbrev maskAdmissible := MaskAdmissibilitySpec.maskAdmissible
abbrev maskLeadingSet := MaskAdmissibilitySpec.maskLeadingSet
abbrev maskWindowError := MaskAdmissibilitySpec.maskWindowError
abbrev maskWindowMinimum := MaskAdmissibilitySpec.maskWindowMinimum
abbrev maskFiniteCost := MaskAdmissibilitySpec.maskFiniteCost

theorem maskPolynomialFiberPadded : MaskAdmissibilitySpec.maskPolynomialFiberPaddedStatement := by
  intro degree bound h t P hP
  induction h with
  | refl =>
      simpa only [MaskAdmissibilitySpec.maskTopAtDegree, lt_irrefl, ite_false] using hP
  | @step bound h ih =>
      obtain ⟨A, _, rfl⟩ := ih
      refine ⟨Fin.snoc (α := fun _ => Circle) A 1, ?_, ?_⟩
      · simp [TopCoordinatesSpec.topCoefficient, MaskAdmissibilitySpec.maskTopAtDegree,
          Nat.lt_succ_of_le h]
      · funext site
        unfold TopCoordinatesSpec.binomialPhase
        conv_rhs => rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_zpow, mul_one, Fin.val_castSucc]

/-- The parametrization by lower coefficients gives precisely the prescribed fiber. -/
theorem range_maskedPolynomial (k : ℕ) (t : Circle) :
    Set.range (maskedPolynomial (k := k) t) = phasePolynomialFiber k t := by
  ext P
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Fin.snoc (α := fun _ => Circle) b t,
      by simp only [TopCoordinatesSpec.topCoefficient, Fin.snoc_last], rfl⟩
  · rintro ⟨A, ht, rfl⟩
    refine ⟨fun j => A j.castSucc, ?_⟩
    change binomialPhase (Fin.snoc (α := fun _ => Circle) (fun j => A j.castSucc) t) =
      binomialPhase A
    congr 1
    funext j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, TopCoordinatesSpec.topCoefficient] using ht.symm
    | cast j => simp only [Fin.snoc_castSucc]

theorem maskWindowError_nonneg (M₁ M₂ : ResidueMask) (a : ProfiniteInt)
    (n : ℕ) (z : ProfiniteInt) (Q : Path Circle) : 0 ≤ maskWindowError M₁ M₂ a n z Q := by
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  exact Finset.sum_nonneg fun h _ => by split_ifs <;> positivity

theorem maskWindowError_le (M₁ M₂ : ResidueMask) (a : ProfiniteInt)
    (n : ℕ) (z : ProfiniteInt) (Q : Path Circle) :
    maskWindowError M₁ M₂ a n z Q ≤ 2 * (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := by
  classical
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  calc
    _ ≤ ∑ _h ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro h _
      split_ifs
      · exact (norm_sub_le _ _).trans (by simp [one_add_one_eq_two])
      · positivity
    _ = _ := by simp [mul_comm]

private theorem continuous_maskedPolynomial_apply (k : ℕ) (t : Circle) (h : ℤ) :
    Continuous (fun lower : Fin k → Circle => maskedPolynomial t lower h) := by
  unfold maskedPolynomial AbstractMaskSpec.maskedPolynomial TopCoordinatesSpec.binomialPhase
  apply continuous_finsetProd
  intro j _
  have hj : Continuous (fun lower : Fin k → Circle => Fin.snoc (α := fun _ => Circle) lower t j) := by
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (continuous_const (y := t))
    | cast i => simpa only [Fin.snoc_castSucc] using (continuous_apply i)
  exact (continuous_zpow _).comp hj

private theorem continuous_windowError_lower (k : ℕ) (M₁ M₂ : ResidueMask)
    (a : ProfiniteInt) (t : Circle) (n : ℕ) (z : ProfiniteInt) :
    Continuous (fun lower : Fin k → Circle => maskWindowError M₁ M₂ a n z (maskedPolynomial t lower)) := by
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  apply continuous_finsetSum
  intro h _
  by_cases hl : 0 < M₁.radius (ResidueSpec.translate h z)
  · simp only [hl, ite_true, Circle.coe_mul]
    have hc : Continuous (fun lower : Fin k → Circle => (maskedPolynomial t lower h : ℂ)) :=
      continuous_subtype_val.comp (continuous_maskedPolynomial_apply k t h)
    exact (continuous_const.sub (continuous_const.mul hc)).norm
  · simpa only [hl, ite_false] using (continuous_const (y := (0 : ℝ)))

private theorem measurable_windowError (M₁ M₂ : ResidueMask) (a : ProfiniteInt)
    (n : ℕ) (Q : Path Circle) : Measurable (fun z => maskWindowError M₁ M₂ a n z Q) := by
  unfold maskWindowError MaskAdmissibilitySpec.maskWindowError
  apply Finset.measurable_sum
  intro h _
  have hs : Measurable (ResidueSpec.translate h) := measurable_add_const _
  have ha : Measurable (fun z : ProfiniteInt => z + a) := measurable_add_const a
  have hm₁ := (measurable_maskPhase M₁).comp hs
  have hm₂ := (measurable_maskPhase M₂).comp (hs.comp ha)
  have hcoe : Measurable (fun c : Circle => (c : ℂ)) := measurable_subtype_coe
  exact ((hcoe.comp hm₁).sub (hcoe.comp (hm₂.mul measurable_const))).norm.ite
    (measurableSet_lt measurable_const (M₁.measurable_radius.comp hs)) measurable_const

theorem maskWindowMinimumLeast : MaskAdmissibilitySpec.maskWindowMinimumLeastStatement := by
  intro k M₁ M₂ a t n z
  let f := fun lower : Fin k → Circle => maskWindowError M₁ M₂ a n z (maskedPolynomial t lower)
  have hbelow : BddBelow (Set.range f) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact maskWindowError_nonneg M₁ M₂ a n z _⟩
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_windowError_lower k M₁ M₂ a t n z).continuousOn
  have hle : ∀ c, f b ≤ f c := fun c => hb (Set.mem_univ c)
  have hmin : maskWindowMinimum k M₁ M₂ a t n z = f b :=
    le_antisymm (ciInf_le hbelow b) (le_ciInf hle)
  change IsLeast (maskWindowError M₁ M₂ a n z '' phasePolynomialFiber k t)
    (maskWindowMinimum k M₁ M₂ a t n z)
  rw [hmin, ← range_maskedPolynomial]
  exact ⟨⟨maskedPolynomial t b, ⟨b, rfl⟩, rfl⟩, by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact hle c⟩

theorem maskWindowMinimumCountable : MaskAdmissibilitySpec.maskWindowMinimumCountableStatement := by
  intro k s _ hd M₁ M₂ a t n z
  exact (hd.ciInf' (continuous_windowError_lower k M₁ M₂ a t n z)).symm

theorem measurable_maskWindowMinimum : MaskAdmissibilitySpec.measurable_maskWindowMinimumStatement := by
  intro k M₁ M₂ a t n
  obtain ⟨s, hc, hd⟩ := TopologicalSpace.exists_countable_dense (Fin k → Circle)
  have : Countable s := hc.to_subtype
  have heq : maskWindowMinimum k M₁ M₂ a t n =
      fun z => ⨅ b : s, maskWindowError M₁ M₂ a n z (maskedPolynomial t b.val) :=
    funext (maskWindowMinimumCountable k s hc hd M₁ M₂ a t n)
  change Measurable (maskWindowMinimum k M₁ M₂ a t n)
  rw [heq]
  exact Measurable.iInf fun b => measurable_windowError M₁ M₂ a n (maskedPolynomial t b.val)

theorem integrable_maskWindowMinimum : MaskAdmissibilitySpec.integrable_maskWindowMinimumStatement := by
  intro k M₁ M₂ a t n
  apply Integrable.of_bound (measurable_maskWindowMinimum k M₁ M₂ a t n).aestronglyMeasurable
    (2 * (Finset.Icc (-(n : ℤ)) (n : ℤ)).card)
  filter_upwards with z
  obtain ⟨Q, _, hQ⟩ := (maskWindowMinimumLeast k M₁ M₂ a t n z).1
  rw [← hQ, Real.norm_of_nonneg (maskWindowError_nonneg M₁ M₂ a n z Q)]
  exact maskWindowError_le M₁ M₂ a n z Q

end
end ComplexShiftLimits
