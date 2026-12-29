import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U239.Main
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch15.RsDensity
import Mathlib.NumberTheory.Real.Irrational

/-! R057-D03-239. The comparison uses only a bound on the tag values. -/
namespace NotesR057.D03.U239
open SingleVariableAnalysis SingleVariableAnalysis.Riemann Set
open Specs.SingleVariableAnalysis.Ch15.RsDensity (derivativeModulus)

theorem boundedComparison : Specs.NotesR057.D03.U239.boundedComparison := by
  intro E _ _ a b hab f α g hf hd hg P t
  let w := derivativeModulus a b g (mesh P)
  let M := Specs.SingleVariableAnalysis.Ch15.RsExistence.supNorm a b f
  let e (i : Fin P.n) := α (P.point i.succ) - α (P.point i.castSucc) -
    cellLength P i * g (t i)
  have control (i : Fin P.n) : ‖e i • f (t i)‖ ≤ M * w * cellLength P i := by
    have he : ‖e i‖ ≤ w * cellLength P i := by
      apply BV.chord_error_le hd P i (t i)
      intro y hy
      exact Stieltjes.Density.norm_sub_le_modulus hg (cell_subset_interval P i hy)
        (cell_subset_interval P i (t i).property)
        ((BV.cell_dist_le_length P i hy (t i).property).trans (cellLength_le_mesh P i))
    have htag : ‖f (t i)‖ ≤ M := le_csSup hf (mem_image_of_mem _ (cell_subset_interval P i (t i).property))
    rw [norm_smul, mul_comm, mul_assoc M]
    exact mul_le_mul htag he (norm_nonneg _) ((norm_nonneg _).trans htag)
  calc
    _ = ‖∑ i : Fin P.n, e i • f (t i)‖ := by
      simp only [Specs.SingleVariableAnalysis.Ch15.RsSums.sumValue,
        Specs.SingleVariableAnalysis.Ch08.Partitions.sumValue, ← Finset.sum_sub_distrib,
        e, cellLength, ← mul_smul, sub_smul]
    _ ≤ ∑ i : Fin P.n, M * w * cellLength P i :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => control i)
    _ = M * w * (b - a) := by rw [← Finset.mul_sum, sum_cellLength]

theorem singletonSums : Specs.NotesR057.D03.U239.singletonSums := by
  intro E _ _ a f α g P t
  have h := n_eq_zero_of_degenerate a P
  have : IsEmpty (Fin P.n) := Fin.isEmpty_iff.mpr h
  refine ⟨h, ?_, ?_⟩ <;>
    simp [Specs.SingleVariableAnalysis.Ch15.RsSums.sumValue,
      Specs.SingleVariableAnalysis.Ch08.Partitions.sumValue]

theorem rationalExample : Specs.NotesR057.D03.U239.rationalExample := by
  unfold Specs.NotesR057.D03.U239.rationalExample
  intro f a b hab
  constructor
  · refine ⟨1, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    by_cases hy : y ∈ range ((↑) : ℚ → ℝ) <;> simp [f, hy]
  intro x hx hc
  obtain ⟨δ, hd, hclose⟩ := Metric.continuousWithinAt_iff.mp hc (1/2) (by norm_num)
  have h : max a (x - δ) < min b (x + δ) := by
    rcases hx with ⟨ha, hb⟩
    exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
  have small (y : ℝ) (hl : max a (x - δ) < y) (hr : y < min b (x + δ)) :
      dist (f y) (f x) < 1/2 := by
    obtain ⟨ha, hu⟩ := max_lt_iff.mp hl
    obtain ⟨hb, hv⟩ := lt_min_iff.mp hr
    apply hclose ⟨ha.le, hb.le⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  obtain ⟨r, hir, hr, hr'⟩ := exists_irrational_btwn h
  have hdist := (dist_triangle_right (f q) (f r) (f x)).trans_lt
    (add_lt_add (small q hq hq') (small r hr hr'))
  have hqmem : (q : ℝ) ∈ range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
  unfold Irrational at hir
  norm_num [f, hqmem, hir, Real.dist_eq] at hdist

end NotesR057.D03.U239
