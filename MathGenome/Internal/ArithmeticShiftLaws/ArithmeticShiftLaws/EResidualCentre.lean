import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EResidualCentre
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ResidualCentre
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import Batteries.Tactic.OpenPrivate

open Filter Finset MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.EResidualCentre

open ComplexShiftLimits.Companion
open EResidualCentreSpec (annulusAverage)

noncomputable section

def modelError : EResidualCentreSpec.modelErrorType := EResidualCentreSpec.modelError

private theorem finiteAverage_eq {K : Type*} [RCLike K]
    (I : Finset ℕ) (b : ℕ → K) :
    LocalUniformity.finiteAverage I b = CoreSpec.finiteAverage I b := by
  unfold LocalUniformity.finiteAverage CoreSpec.finiteAverage
  rw [Finset.expect_eq_sum_div_card]

private theorem annulusAverage_eq {K : Type*} [RCLike K] (X : ℕ) (b : ℕ → K) :
    ResidualCentreSpec.annulusAverage X b = annulusAverage X b :=
  finiteAverage_eq _ _

private theorem prefixAverage_eq {K : Type*} [RCLike K] (N : ℕ) (b : ℕ → K) :
    LocalUniformity.finiteAverage (Icc 1 N) b = CoreSpec.prefixAverage N b := by
  rw [finiteAverage_eq]
  simp [CoreSpec.finiteAverage, CoreSpec.prefixAverage, Nat.card_Icc]

private theorem phaseMean_eq (N : ℕ) (b : ℕ → ℂ) :
    ShiftLimits.Phase.mean N b = CoreSpec.prefixAverage N b := rfl

private theorem window_eq (s m : ℕ) (b : ℕ → ℂ) (u : ℕ) :
    ACubeDataSpec.aValue s m b (u : ℤ) = CubeWindowsSpec.aValue s m b u := rfl

private theorem modelError_matches (select : EDataSpec.TieRule) (s m : ℕ) :
    ResidualCentreSpec.modelError select s m = EResidualCentreSpec.modelError select s m := by
  simp only [ResidualCentreSpec.modelError, EResidualCentreSpec.modelError, annulusAverage_eq]
  rfl

open private modelError_eq from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ResidualCentre in
theorem modelErrorTendstoZero : EResidualCentreSpec.modelErrorTendstoZeroStatement := by
  intro select hselect s hs
  convert ShiftLimits.ModelError.delta_tendsto_zero select hselect s hs using 1
  funext m
  exact (modelError_matches select s m).symm.trans
    (modelError_eq select s m)

theorem residualCentre : EResidualCentreSpec.residualCentreStatement := by
  intro select hselect s hs
  obtain ⟨C, K, hC, hK, hlim, hrow⟩ := ResidualCentre.residualCentre select hselect s hs
  refine ⟨C, K, hC, hK, ?_, ?_⟩
  · simpa only [modelError_matches] using hlim
  · intro N a hN hprime hdist
    have h := hrow N a ⟨hN.1, hN.2, hprime, hdist⟩
    simp only [modelError_matches, annulusAverage_eq, prefixAverage_eq] at h
    simpa only [finiteAverage_eq, phaseMean_eq, window_eq,
      ShiftLimits.Phase.toArithmeticSequence] using h

theorem integerWindowAverage : EResidualCentreSpec.integerWindowAverageStatement := by
  intro s m X b _ _ _
  let g : ℝ → ℝ := fun x =>
    LocalUniformity.CubeSpec.intervalGowers s ⟨x, (m : ℝ)⟩ (LocalUniformity.zeroExtend b)
  let w : ℕ → ℝ := fun u => ACubeDataSpec.aValue s m b (u : ℤ)
  have cell (k : ℕ) :
      (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)).EqOn g (fun _ => w (k + 1)) := by
    intro x hx
    refine OrdinaryV89.CubeIntervals.unitCell s m b (k + 1) x (by omega) ?_ hx.2
    have hlo := hx.1
    push_cast
    linarith
  have integrableCell (k : ℕ) : IntervalIntegrable g volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by exact_mod_cast Nat.le_succ k)]
    rw [integrableOn_congr_fun (cell k) measurableSet_Ioo]
    exact integrableOn_const (by simp)
  have integralCell (k : ℕ) :
      (∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x) = w (k + 1) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast Nat.le_succ k) (cell k)]
    simp
  have hX : X ≤ 2 * X := by omega
  have hi := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k : ℝ)) hX (fun k _ => integrableCell k)
  have hsum : (∑ k ∈ Ico X (2 * X), w (k + 1)) = ∑ u ∈ Ioc X (2 * X), w u := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k hk
      simp only [mem_Ico, mem_Ioc] at *
      omega
    · intro k _ l _ h
      omega
    · intro u hu
      simp only [mem_Ico, mem_Ioc] at *
      refine ⟨u - 1, ?_, by omega⟩
      omega
  change (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)), g x) / (X : ℝ) =
    annulusAverage X w
  have hreal : (X : ℝ) ≤ 2 * (X : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) X]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hreal]
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← hi]
  simp only [integralCell, hsum, annulusAverage, CoreSpec.finiteAverage, Nat.card_Ioc]
  congr 1
  have hlen : 2 * X - X = X := by omega
  rw [hlen]

end

end ArithmeticShiftLaws.EResidualCentre
