import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WindowIntegral
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.AnalyticData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeWindows

open LocalUniformity MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.Companion.WindowIntegral

/-- Translate a real window to the zero-based block of its integer points. -/
theorem translate (s : ℕ) (x H : ℝ) (f : IntegerSequence) :
    CubeWindows.intervalGowers s ⟨x, H⟩ f =
      CubeWindows.blockGowers s (⌊x + H⌋ - ⌊x⌋).toNat (fun i => f (⌊x⌋ + 1 + i)) :=
  CubeWindows.intervalGowers_translate s x H f

/-- The interval norm is constant on the unit cell with right endpoint `u`. -/
theorem unitCell (s H : ℕ) (b : ArithmeticSequence) (u : ℕ) (x : ℝ)
    (hu : 0 < u) (hl : (u : ℝ) - 1 ≤ x) (hr : x < (u : ℝ)) :
    CubeWindows.intervalGowers s ⟨x, H⟩ (zeroExtend b) = CubeWindows.A s H b u :=
  OrdinaryV89.CubeIntervals.unitCell s H b u x hu hl hr

/-- Integrate cell by cell. Each cell is integrable by almost-everywhere equality
with a constant, so this applies to arbitrary rows, including model remainders. -/
theorem integerIntegral (s H : ℕ) (b : ArithmeticSequence) (X : ℕ) :
    (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)),
      CubeWindows.intervalGowers s ⟨x, H⟩ (zeroExtend b) ∂volume) =
      ∑ u ∈ Finset.Ioc X (2 * X), CubeWindows.A s H b u := by
  let f (x : ℝ) := CubeWindows.intervalGowers s ⟨x, H⟩ (zeroExtend b)
  have hcast (k : ℕ) : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
  have hle (k : ℕ) : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hcell (k : ℕ) : Set.EqOn f (fun _ => CubeWindows.A s H b (k + 1))
      (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro x hx
    apply unitCell s H b (k + 1) x (Nat.succ_pos k) _ hx.2
    rw [hcast, add_sub_cancel_right]
    exact hx.1.le
  have hint (k : ℕ) : IntervalIntegrable f volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    apply intervalIntegrable_const.congr_uIoo
    rw [Set.uIoo_of_le (hle k)]
    exact (hcell k).symm
  have hX : X ≤ 2 * X := by omega
  have hXreal : (X : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast hX
  change (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)), f x ∂volume) = _
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hXreal,
    ← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ => (k : ℝ)) hX (fun k _ => hint k)]
  calc
    _ = ∑ k ∈ Finset.Ico X (2 * X), CubeWindows.A s H b (k + 1) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_congr_Ioo_of_le (hle k) (hcell k), hcast]
      simp
    _ = _ := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_Ioc] at *
        omega
      · intro k _ l _ h
        omega
      · intro u hu
        simp only [Finset.mem_Ioc] at hu
        refine ⟨u - 1, Finset.mem_Ico.mpr ⟨?_, ?_⟩, by omega⟩ <;> omega

/-- The dyadic integral divided by its length is the uniform mean of the block norms. -/
theorem meanLocalGowers (s H : ℕ) (b : ArithmeticSequence) (X : ℕ) :
    AnalyticData.meanLocalGowers s b X H =
      𝔼 u ∈ Finset.Ioc X (2 * X), CubeWindows.A s H b u := by
  change
    (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)),
      CubeWindows.intervalGowers s ⟨x, H⟩ (zeroExtend b) ∂volume) / (X : ℝ) = _
  have hcard : (Finset.Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
  rw [integerIntegral, Finset.expect_eq_sum_div_card, hcard]

end ComplexShiftLimits.Companion.WindowIntegral
