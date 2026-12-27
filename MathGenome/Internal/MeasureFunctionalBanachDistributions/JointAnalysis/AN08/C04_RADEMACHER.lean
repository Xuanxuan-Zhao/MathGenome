import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_RADEMACHER
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.RadLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_KHINTCHINE
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

noncomputable section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
open Specs.JointAnalysis.AN08.SignLaw
namespace JointAnalysis.AN08.RadCopy

abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev X (p : ℝ≥0∞) := Lp ℝ p radMeasure
def unit (i : ℕ) : H := lp.single 2 i 1
def inc := Finsupp.linearCombination ℝ unit

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem digit_mem (i : ℕ) : MemLp (rademacher (i+1)) p radMeasure := by
  have : IsFiniteMeasure radMeasure := by
    unfold radMeasure Specs.radMeasure
    infer_instance
  exact MemLp.of_bound (measurable_rademacher _).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, abs_rademacher])

def digit (i : ℕ) : X p := (digit_mem p i).toLp _

omit [Fact (1 ≤ p)] in
theorem digit_ae (i : ℕ) : ⇑(digit p i) =ᵐ[radMeasure] rademacher (i+1) :=
  (digit_mem p i).coeFn_toLp

private theorem norm_sign (hp : p ≠ ∞) (N : ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ Finset.range N, a i • digit p i‖ =
      moment p.toReal (signSum (fun i : Fin N => a i.val)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  let f := ∑ i : Fin N, a i.val • digit p i.val
  have he : ⇑f =ᵐ[radMeasure] fun x =>
      ∑ i : Fin N, rademacher (i.val+1) x • a i.val := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    filter_upwards [ae_all_iff.2 (fun i : Fin N =>
      (Lp.coeFn_smul (a i.val) (digit p i.val)).and (digit_ae p i.val))] with x hx
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hx i).1, Pi.smul_apply, (hx i).2, smul_eq_mul, smul_eq_mul, mul_comm]
  change ‖f‖ = _
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp (Lp.aestronglyMeasurable f)]
  unfold moment signSum
  rw [one_div]
  congr 1
  refine Eq.trans (integral_congr_ae (he.fun_comp (fun y : ℝ => ‖y‖ ^ p.toReal))) ?_
  exact radLaw N rademacher (fun _ => .rfl)
    (fun v => ‖∑ i, v i • a i.val‖ ^ p.toReal)

private theorem scale_unit (i : ℕ) (c : ℝ) :
    c • unit i = lp.single 2 i c := by
  rw [unit, ← lp.single_smul, smul_eq_mul, mul_one]

private theorem norm_units (N : ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ Finset.range N, a i • unit i‖ =
      Real.sqrt (∑ i : Fin N, a i.val ^ 2) := by
  simp_rw [scale_unit]
  rw [Fin.sum_univ_eq_sum_range (fun i => a i ^ 2) N]
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 2)
    (by norm_num) a (Finset.range N)
  norm_num [Real.norm_eq_abs, sq_abs] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

private theorem dense_inc : DenseRange inc := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
  apply Eventually.of_forall
  intro s
  refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
  simp only [inc, map_sum, Finsupp.linearCombination_single, scale_unit]

theorem synthesis (hp : p ≠ ∞) :
    ∃ S : H →L[ℝ] X p, (∀ i, S (unit i) = digit p i) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ x, A * ‖x‖ ≤ ‖S x‖ := by
  obtain ⟨A, B, hA, _, h⟩ := D01_KHINTCHINE.khintchine p.toReal
    (ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))) hp)
  let T := Finsupp.linearCombination ℝ (digit p)
  have bounds (a : ℕ →₀ ℝ) : A * ‖inc a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ B * ‖inc a‖ := by
    obtain ⟨N, hN⟩ := a.support.exists_nat_subset_range
    have hs : a ∈ Finsupp.supported ℝ ℝ (↑(Finset.range N) : Set ℕ) := hN
    unfold inc T
    rw [Finsupp.linearCombination_apply_of_mem_supported ℝ hs,
      Finsupp.linearCombination_apply_of_mem_supported ℝ hs, norm_units, norm_sign p hp]
    exact h N (fun i => a i.val)
  let S := T.extendOfNorm inc
  have eq (a : ℕ →₀ ℝ) : S (inc a) = T a :=
    LinearMap.extendOfNorm_eq dense_inc ⟨B, fun b => (bounds b).2⟩ a
  refine ⟨S, fun i => ?_, A, hA, fun x => ?_⟩
  · simpa only [inc, T, Finsupp.linearCombination_single, one_smul] using
      eq (Finsupp.single i 1)
  · refine dense_inc.induction_on (p := fun y => A * ‖y‖ ≤ ‖S y‖) x
      (isClosed_le (continuous_const.mul continuous_norm) S.continuous.norm) fun a => ?_
    rw [eq]
    exact (bounds a).1

private theorem range_eq (S : H →L[ℝ] X p) (A : ℝ) (hA : 0 < A)
    (low : ∀ x, A * ‖x‖ ≤ ‖S x‖) :
    LinearMap.range S.toLinearMap =
      (Submodule.span ℝ (Set.range (fun i => S (unit i)))).topologicalClosure := by
  let V := Submodule.span ℝ (Set.range (fun i => S (unit i)))
  have anti : AntilipschitzWith ⟨A⁻¹, by positivity⟩ S :=
    S.antilipschitz_of_bound fun x => (le_inv_mul_iff₀ hA).2 (low x)
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    apply V.isClosed_topologicalClosure.mem_of_tendsto
      ((lp.hasSum_single (by norm_num) x).mapL S)
    apply Eventually.of_forall
    intro s
    apply V.le_topologicalClosure
    apply Submodule.sum_mem
    intro i _
    rw [← scale_unit, map_smul]
    exact V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine V.topologicalClosure_minimal (Submodule.span_le.mpr ?_)
      (anti.isClosed_range S.uniformContinuous)
    rintro _ ⟨i, rfl⟩
    exact ⟨unit i, rfl⟩

private theorem left_inverse (h : 1 < p) (S : H →L[ℝ] X p)
    (hs : ∀ i, S (unit i) = digit p i) :
    ∃ R : X p →L[ℝ] H, Function.LeftInverse R S := by
  let q := p.conjExponent
  have hq : p.HolderConjugate q := inferInstance
  have : Fact (1 ≤ q) := ⟨by unfold q ENNReal.conjExponent; exact le_self_add⟩
  have ht : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 h).ne
  obtain ⟨T, ht', _⟩ := synthesis q ht
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing radMeasure p q
  let D : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R : X p →L[ℝ] H := D.comp ((T.precomp ℝ).comp B)
  have coord (f : X p) (j : ℕ) : R f j = ∫ x, f x * digit q j x ∂radMeasure := by
    have e : ⟪R f, unit j⟫ = B f (T (unit j)) :=
      InnerProductSpace.toDual_symm_apply (y := (T.precomp ℝ) (B f)) (x := unit j)
    rw [ht', unit, lp.inner_single_right, Real.inner_apply, mul_one] at e
    exact e.trans (ContinuousLinearMap.lpPairing_eq_integral _ _ _)
  have fix (i : ℕ) : R (S (unit i)) = unit i := by
    ext j
    rw [hs, coord, radOrthogonal i j _ _ (digit_ae p i) (digit_ae q j)]
    by_cases hij : i = j
    · subst j
      simp [unit]
    · rw [ite_eq_right hij, unit, lp.single_apply_ne _ _ _ (Ne.symm hij)]
  refine ⟨R, fun x => ?_⟩
  refine dense_inc.induction_on (p := fun y => R (S y) = y) x
    (isClosed_eq (R.continuous.comp S.continuous) continuous_id) fun a => ?_
  simp only [inc, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, fix]

theorem rademacherCopy (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ S : H →L[ℝ] X p,
      (∀ i, ⇑(S (unit i)) =ᵐ[radMeasure] rademacher (i+1)) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ x, A * ‖x‖ ≤ ‖S x‖) ∧
      LinearMap.range S.toLinearMap =
        (Submodule.span ℝ (Set.range (fun i => S (unit i)))).topologicalClosure ∧
      (1 < p → ∃ P : X p →L[ℝ] X p,
        (∀ y, P (P y) = P y) ∧ LinearMap.range P.toLinearMap = LinearMap.range S.toLinearMap) := by
  obtain ⟨S, hs, A, hA, low⟩ := synthesis p hp
  refine ⟨S, fun i => ?_, ⟨A, hA, low⟩, range_eq p S A hA low, fun h => ?_⟩
  · rw [hs]
    exact digit_ae p i
  obtain ⟨R, hr⟩ := left_inverse p h S hs
  refine ⟨S.comp R, fun y => congrArg S (hr (R y)), ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨R z, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨S x, congrArg S (hr x)⟩

end JointAnalysis.AN08.RadCopy
