import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.LittlewoodData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbelInterior
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.Exp

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01.Littlewood

theorem sample_mem (N : {N : ℕ // 0 < N}) (j : ℕ) (hj : 0 < j) :
    t j N ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr hj))
      (Nat.cast_pos.mpr N.property))⟩

theorem sample_tendsto (j : ℕ) (hj : 0 < j) :
    Tendsto (t j) atTop (𝓝[<] (1 : ℝ)) := by
  have hv : Tendsto (fun N : {N : ℕ // 0 < N} => N.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (⟨k+1, Nat.succ_pos k⟩ : {N : ℕ // 0 < N})] with N hN
    exact (Nat.le_succ k).trans hN
  have hr : Tendsto (fun N : {N : ℕ // 0 < N} => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hv
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => (sample_mem N j hj).2⟩
  simpa only [Real.exp_zero] using!
    ((tendsto_const_nhds (x := -(j : ℝ))).div_atTop hr).rexp

private theorem sample_pow (n j : ℕ) (N : {N : ℕ // 0 < N}) :
    t n N ^ j = t j N ^ n := by
  unfold t Specs.FourVolumes.AN01.Littlewood.t
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  ring

theorem polynomialAbelLimit (a : ℕ → ℝ) (S : ℝ) (A : ℝ → ℝ)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r))
    (hlim : Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S))
    (P : Polynomial ℝ) (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 1) :
    let J := (Finset.range (P.natDegree + 1)).erase 0
    (∀ (N : {N : ℕ // 0 < N}) (j : ℕ), 0 < j → t j N ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∑ j ∈ J, P.coeff j) = 1 ∧
    (∀ N, RealSeriesAbsolutelyConverges (weightedTerm a P N)) ∧
    ∃ h : ∀ N, Summable (weightedTerm a P N),
      (∀ N, Q a P N (h N) = ∑ j ∈ J, P.coeff j * A (t j N)) ∧
      Tendsto (fun N => Q a P N (h N)) atTop (𝓝 S) := by
  intro J
  have pos : ∀ j ∈ J, 0 < j := fun _ hj => Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1
  have heval (x : ℝ) : P.eval x = ∑ j ∈ J, P.coeff j * x ^ j := by
    rw [Polynomial.eval_eq_sum_range, ← Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (Nat.succ_pos P.natDegree))]
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, zero_mul, zero_add]
  have hc : (∑ j ∈ J, P.coeff j) = 1 := by
    simpa only [one_pow, mul_one] using (heval 1).symm.trans h1
  have hs (N : {N : ℕ // 0 < N}) :
      HasSum (weightedTerm a P N) (∑ j ∈ J, P.coeff j * A (t j N)) := by
    have hw : weightedTerm a P N =
        fun n => ∑ j ∈ J, P.coeff j * (a n * t j N ^ n) := by
      funext n
      change a n * P.eval (t n N) = _
      rw [heval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [sample_pow, mul_left_comm]
    rw [hw]
    refine hasSum_sum (f := fun j n => P.coeff j * (a n * t j N ^ n)) ?_
    intro j hj
    obtain ⟨hl, hu⟩ := sample_mem N j (pos j hj)
    exact (realAbelInterior a A hA _ hl hu).2.mul_left _
  refine ⟨sample_mem, hc, fun N => (realAbsolute_iff_summable_norm _).mpr
    (hs N).summable.norm, fun N => (hs N).summable, fun N => (hs N).tsum_eq, ?_⟩
  have ht := tendsto_finsetSum (f := fun j N => P.coeff j * A (t j N))
    (a := fun j => P.coeff j * S) J fun j hj =>
      (hlim.comp (sample_tendsto j (pos j hj))).const_mul (P.coeff j)
  rw [← Finset.sum_mul, hc, one_mul] at ht
  exact ht.congr' (Eventually.of_forall fun N => (hs N).tsum_eq.symm)

end FourVolumes.AN01.Littlewood
