import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineThreePoint
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFixedOrder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFixedOrder
open Filter
open scoped Topology

namespace OrdinaryV89.AffineThreePoint

open AffineThreePointSpec

private theorem liouville_oneBounded : OneBounded liouville := by
  intro n hn
  simp [LocalUniformity.liouville, ArithmeticFunction.liouville_apply hn.ne', norm_pow]

private theorem liouville_coprimeMultiplicative :
    LocalUniformity.CoprimeMultiplicative liouville := by
  intro m n _ _ _
  simp [LocalUniformity.liouville, ArithmeticFunction.liouville_apply_mul]

private def shifts (h l : ℤ) : Fin 3 → ℤ := ![0, h, l]

private def forms (h l : ℤ) (i : Fin 3) : AffineForm :=
  ⟨1, shifts h l i, Nat.one_pos⟩

private def factors (b₂ b₃ : ArithmeticSequence) : Fin 3 → ArithmeticSequence :=
  ![liouville, b₂, b₃]

private theorem distinct_ratios (h l : ℤ) (hh : 0 < h) (hl : h < l) :
    Function.Injective (fun i => (forms h l i).ratio) := by
  have hinj : Function.Injective (shifts h l) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [shifts] at hij; omega)
  intro i j hij
  apply hinj
  have hc : (shifts h l i : ℚ) = (shifts h l j : ℚ) := by
    simpa [forms, AffineForm.ratio] using hij
  exact_mod_cast hc

private theorem eval_pos (h l : ℤ) (hh : 0 < h) (hl : h < l) (n : ℕ)
    (hn : 1 ≤ n) (i : Fin 3) : 0 < (forms h l i).eval n := by
  fin_cases i
  · change 0 < 1 * (n : ℤ) + 0
    omega
  · change 0 < 1 * (n : ℤ) + h
    omega
  · change 0 < 1 * (n : ℤ) + l
    omega

private theorem affine_average_eq (X : ℝ) (h l : ℤ) (hh : 0 < h) (hl : h < l)
    (b₂ b₃ : ArithmeticSequence) :
    positiveAffinePrefixAverage X (forms h l) (factors b₂ b₃) (fun _ => 1) =
      prefixAverage X (fun n =>
        liouville n * b₂ ((n : ℤ) + h).toNat * b₃ ((n : ℤ) + l).toNat) := by
  unfold positiveAffinePrefixAverage prefixAverage
  have hfilter : ∀ n ∈ prefixIndices X, ∀ i, 0 < (forms h l i).eval n :=
    fun n hn i => eval_pos h l hh hl n (Finset.mem_Icc.mp hn).1 i
  rw [Finset.filter_true_of_mem hfilter]
  apply congrArg (fun z : ℂ => z / (X : ℂ))
  apply Finset.sum_congr rfl
  intro n _
  rw [one_mul, Fin.prod_univ_three]
  change liouville (1 * (n : ℤ) + 0).toNat * b₂ (1 * (n : ℤ) + h).toNat *
    b₃ (1 * (n : ℤ) + l).toNat = _
  simp

theorem mixedThreePoint_conditional (fixedOrder : AffineFixedOrderSpec.fixedOrderStatement) :
    mixedThreePointStatement := by
  intro h l hh hl b₂ b₃ hb₂ hb₃ hm₂ hm₃ hC
  have hb : ∀ i, OneBounded (factors b₂ b₃ i) := by
    intro i
    fin_cases i
    · exact liouville_oneBounded
    · exact hb₂
    · exact hb₃
  have hm : ∀ i, LocalUniformity.CoprimeMultiplicative (factors b₂ b₃ i) := by
    intro i
    fin_cases i
    · exact liouville_coprimeMultiplicative
    · exact hm₂
    · exact hm₃
  have hk : 2 ≤ (3 : ℕ) := by decide
  have hfirst : factors b₂ b₃ ⟨0, Nat.zero_lt_of_lt hk⟩ = liouville := rfl
  have hC' : C_s 3 (factors b₂ b₃ ⟨0, Nat.zero_lt_of_lt hk⟩) := by
    rw [hfirst]
    exact hC
  have hfixed : WeightedAffineCancellation (forms h l) (factors b₂ b₃) :=
    fixedOrder 3 hk (factors b₂ b₃) hb hm hC' (forms h l) (distinct_ratios h l hh hl)
  have hweight : BoundedPeriodic (fun _ => (1 : ℂ)) :=
    ⟨⟨1, zero_le_one, by simp⟩, ⟨1, Nat.one_pos, by simp⟩⟩
  have hlimit := hfixed _ hweight
  exact (hlimit.congr (fun X => affine_average_eq X h l hh hl b₂ b₃)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)

theorem threePoint_conditional (fixedOrder : AffineFixedOrderSpec.fixedOrderStatement) :
    threePointStatement := by
  intro h l hh hl hC
  exact mixedThreePoint_conditional fixedOrder h l hh hl liouville liouville
    liouville_oneBounded liouville_oneBounded
    liouville_coprimeMultiplicative liouville_coprimeMultiplicative hC

end OrdinaryV89.AffineThreePoint

theorem _root_.«OrdinaryV89».«AffineThreePoint».«mixedThreePoint» : _root_.«OrdinaryV89».«AffineThreePointSpec».«mixedThreePointStatement» :=
  @_root_.«OrdinaryV89».«AffineThreePoint».«mixedThreePoint_conditional» (@_root_.«OrdinaryV89».«AffineFixedOrder».«fixedOrder»)
theorem _root_.«OrdinaryV89».«AffineThreePoint».«threePoint» : _root_.«OrdinaryV89».«AffineThreePointSpec».«threePointStatement» :=
  @_root_.«OrdinaryV89».«AffineThreePoint».«threePoint_conditional» (@_root_.«OrdinaryV89».«AffineFixedOrder».«fixedOrder»)
