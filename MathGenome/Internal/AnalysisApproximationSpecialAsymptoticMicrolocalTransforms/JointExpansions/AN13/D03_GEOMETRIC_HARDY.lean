import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D03_GEOMETRIC_HARDY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ScaleData
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic

open scoped ENNReal NNReal
open MeasureTheory
namespace JointExpansions.AN13

private theorem powSup {p : ℝ} (hp : 0 < p) (a : ℕ → ℝ≥0∞) :
    (⨆ i, a i) ^ p = ⨆ i, a i ^ p := by
  apply le_antisymm
  · apply (ENNReal.le_rpow_inv_iff hp).mp
    exact iSup_le fun i => (ENNReal.le_rpow_inv_iff hp).mpr (le_iSup (fun j => a j ^ p) i)
  exact iSup_le fun i => ENNReal.rpow_le_rpow (le_iSup a i) hp.le

private theorem powSum (f : ℕ → ℕ → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑' j, (∑' l, f l j) ^ p) =
      ⨆ n, ∑' j, (∑ l ∈ Finset.range n, f l j) ^ p := by
  let g := fun n j => (∑ l ∈ Finset.range n, f l j) ^ p
  have hm : Monotone g := by
    intro m n h j
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset
      (Finset.range_mono h)) hp.le
  have hi := lintegral_iSup (μ := Measure.count) (f := g)
    (fun _ => measurable_of_countable _) hm
  simp only [lintegral_count] at hi
  refine Eq.trans (tsum_congr fun j => ?_) hi
  rw [ENNReal.tsum_eq_iSup_nat, powSup hp]

private theorem shiftSum (a : ℕ → ℝ≥0∞) (l : ℕ) {p : ℝ} (hp : 0 < p) :
    (∑' j : ℕ, (if l ≤ j then a (j-l) else 0) ^ p) ≤ ∑' j, a j ^ p := by
  have hi : Function.Injective (fun j : ℕ => j + l) := fun _ _ h => Nat.add_right_cancel h
  rw [← hi.tsum_eq]
  · simp
  · intro j hj
    by_cases h : l ≤ j
    · exact ⟨j-l, Nat.sub_add_cancel h⟩
    · exact False.elim (hj (by simp [h, ENNReal.zero_rpow_of_pos hp]))

private theorem triangle (p t : ℝ) (hp : 0 < p)
    (ht : (p ≤ 1 ∧ t = p) ∨ (1 ≤ p ∧ t = 1)) (f g : ℕ → ℝ≥0∞) :
    ((∑' j, (f j + g j) ^ p) ^ p⁻¹) ^ t ≤
      ((∑' j, f j ^ p) ^ p⁻¹) ^ t + ((∑' j, g j ^ p) ^ p⁻¹) ^ t := by
  rcases ht with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · simp only [ENNReal.rpow_inv_rpow hp.ne']
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun j => ENNReal.rpow_add_le_add_rpow _ _ hp.le h
  · simpa only [one_div, lintegral_count, Pi.add_apply, ENNReal.rpow_one] using
      ENNReal.lintegral_Lp_add_le (μ := Measure.count) (f := f) (g := g)
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable h

private noncomputable def seqLp (p : ℝ) (a : ℕ → ℝ≥0∞) :=
  (∑' j, a j ^ p) ^ p⁻¹

private theorem finiteBound (ρ : ℝ≥0∞) (p t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (hc : (p ≤ 1 ∧ t = p) ∨ (1 ≤ p ∧ t = 1))
    (a : ℕ → ℝ≥0∞) (b : ℕ → ℕ → ℝ≥0∞)
    (hb : ∀ l, (∑' j, b l j ^ p) ≤ ∑' j, a j ^ p) (n : ℕ) :
    seqLp p (fun j => ∑ l ∈ Finset.range n, ρ ^ l * b l j) ^ t ≤
      (∑ l ∈ Finset.range n, (ρ ^ t) ^ l) * seqLp p a ^ t := by
  induction n with
  | zero =>
    simp [seqLp, ENNReal.zero_rpow_of_pos hp, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp),
      ENNReal.zero_rpow_of_pos ht]
  | succ n ih =>
    simp only [Finset.sum_range_succ, add_mul]
    refine (triangle p t hp hc (fun j => ∑ l ∈ Finset.range n, ρ ^ l * b l j)
      (fun j => ρ ^ n * b n j)).trans (add_le_add ih ?_)
    simp only [seqLp, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_pos.mpr hp).le, ENNReal.rpow_rpow_inv hp.ne',
      ENNReal.mul_rpow_of_nonneg _ _ ht.le]
    rw [← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ), ENNReal.rpow_mul_natCast]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow
      (ENNReal.rpow_le_rpow (hb n) (inv_pos.mpr hp).le) ht.le) _

private theorem seriesBound (ρ : ℝ≥0∞) (p t : ℝ) (hp : 0 < p) (ht : 0 < t)
    (hc : (p ≤ 1 ∧ t = p) ∨ (1 ≤ p ∧ t = 1))
    (a : ℕ → ℝ≥0∞) (b : ℕ → ℕ → ℝ≥0∞)
    (hb : ∀ l, (∑' j, b l j ^ p) ≤ ∑' j, a j ^ p) :
    seqLp p (fun j => ∑' l, ρ ^ l * b l j) ≤
      (∑' l : ℕ, (ρ ^ t) ^ l) ^ t⁻¹ * seqLp p a := by
  apply (ENNReal.rpow_le_rpow_iff ht).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.rpow_inv_rpow ht.ne']
  unfold seqLp
  rw [powSum (fun l j => ρ ^ l * b l j) hp, powSup (inv_pos.mpr hp), powSup ht]
  refine iSup_le fun n => (finiteBound ρ p t hp ht hc a b hb n).trans ?_
  exact mul_le_mul_left (ENNReal.sum_le_tsum _) _

private theorem finiteConstant (x : ℝ≥0∞) (hx : x ≠ ⊤) :
    ∃ C : ℝ≥0, 0 < C ∧ x ≤ C := by
  refine ⟨x.toNNReal + 1, by positivity, ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hx]
  exact le_self_add

private theorem supBound (ρ : ℝ≥0∞) (a : ℕ → ℝ≥0∞) (b : ℕ → ℕ → ℝ≥0∞)
    (hb : ∀ l j, b l j ≤ ⨆ i, a i) :
    (⨆ j, ∑' l, ρ ^ l * b l j) ≤ (∑' l : ℕ, ρ ^ l) * ⨆ i, a i := by
  rw [← ENNReal.tsum_mul_right]
  exact iSup_le fun j => ENNReal.tsum_le_tsum fun l => mul_le_mul_right (hb l j) _

theorem geometricHardy :
  ∀ (ρ : ℝ≥0∞), 0 < ρ → ρ < 1 → ∀ q : ScaleExponent,
    ∃ C : ℝ≥0, 0 < C ∧ ∀ a : ℕ → ℝ≥0∞,
      ellQ q (fun j : ℕ =>
        ∑' l : ℕ, ρ ^ l * (if l ≤ j then a (j - l) else 0)) ≤ C * ellQ q a ∧
      ellQ q (fun j : ℕ =>
        ∑' l : ℕ, ρ ^ l * a (j + l)) ≤ C * ellQ q a := by
  intro ρ _ hρ q
  by_cases hq : q.val = ⊤
  · obtain ⟨C, hC, h⟩ := finiteConstant _ (tsum_geometric_lt_top.mpr hρ).ne
    refine ⟨C, hC, fun a => ?_⟩
    simp only [ScaleDataSpec.ellQ, ite_eq_left hq]
    constructor
    · refine (supBound ρ a (fun l j => if l ≤ j then a (j-l) else 0) ?_).trans
        (mul_le_mul_left h _)
      intro l j
      split
      · exact le_iSup a _
      · exact zero_le
    · exact (supBound ρ a (fun l j => a (j+l)) (fun _ _ => le_iSup a _)).trans
        (mul_le_mul_left h _)
  · let p := q.val.toReal
    have hp : 0 < p := ENNReal.toReal_pos q.property.ne' hq
    let t := min p 1
    have ht : 0 < t := lt_min hp zero_lt_one
    have hc : (p ≤ 1 ∧ t = p) ∨ (1 ≤ p ∧ t = 1) := by
      rcases le_total p 1 with h | h
      · exact Or.inl ⟨h, min_eq_left h⟩
      · exact Or.inr ⟨h, min_eq_right h⟩
    obtain ⟨C, hC, h⟩ := finiteConstant _ (ENNReal.rpow_ne_top_of_nonneg
      (inv_pos.mpr ht).le (tsum_geometric_lt_top.mpr (ENNReal.rpow_lt_one hρ ht)).ne)
    refine ⟨C, hC, fun a => ?_⟩
    simp only [ScaleDataSpec.ellQ, ite_eq_right hq]
    constructor
    · exact (seriesBound ρ p t hp ht hc a (fun l j => if l ≤ j then a (j-l) else 0)
        (fun l => shiftSum a l hp)).trans (mul_le_mul_left h _)
    · refine (seriesBound ρ p t hp ht hc a (fun l j => a (j+l)) ?_).trans
        (mul_le_mul_left h _)
      intro l
      exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun j => j+l)
        (fun _ _ e => Nat.add_right_cancel e) (fun j => a j ^ p)

end JointExpansions.AN13
