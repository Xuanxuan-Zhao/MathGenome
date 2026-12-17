import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SmallPrimeComparison
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeIndependence
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.Companion.SmallPrimeComparison

open ShiftLimits
open ShiftLimits.SmallPrimeModel
open ShiftLimits.SmallPrimeIndependence
open SmallPrimeComparisonSpec

open private tendsto_comparisonError from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeModel
open private norm_dyadicMean_le from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallPrimeIndependence

theorem comparisonBound : comparisonBoundStatement := SmallPrimeModel.comparisonBound

theorem error_tendsto_zero : errorTendsToZeroStatement := tendsto_comparisonError

theorem comparison : comparisonStatement := SmallPrimeModel.comparison

theorem marginalComparison : marginalComparisonStatement := SmallPrimeModel.marginalComparison

theorem normalizationBound : normalizationBoundStatement := by
  intro X hX f hf
  have hx : 0 < X := zero_lt_one.trans_le hX
  have htwo : 0 ≤ 2 * X := by positivity
  let s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  have hfloor : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  have hcard : (s.card : ℝ) = (⌊2 * X⌋₊ : ℝ) - (⌊X⌋₊ : ℝ) := by
    rw [show s.card = ⌊2 * X⌋₊ - ⌊X⌋₊ by simp [s], Nat.cast_sub hfloor]
  have hlow := Nat.floor_le hx.le
  have hupp := Nat.lt_floor_add_one X
  have hlow₂ := Nat.floor_le htwo
  have hupp₂ := Nat.lt_floor_add_one (2 * X)
  have hsreal : 0 < (s.card : ℝ) := by linarith
  have hs : (s.card : ℂ) ≠ 0 := by exact_mod_cast hsreal.ne'
  have hx' : (X : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have herror : |(s.card : ℝ) - X| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hnormalize : intervalMean X f - dyadicMean X f =
      (((s.card : ℂ) - (X : ℂ)) / (X : ℂ)) * dyadicMean X f := by
    change (∑ n ∈ s, f n) / (X : ℂ) - (∑ n ∈ s, f n) / (s.card : ℂ) = _
    unfold dyadicMean
    change _ = _ * ((∑ n ∈ s, f n) / (s.card : ℂ))
    field_simp
  rw [hnormalize, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hcomplex : ‖(s.card : ℂ) - (X : ℂ)‖ ≤ 1 := by exact_mod_cast herror
  calc
    _ ≤ ‖(s.card : ℂ) - (X : ℂ)‖ / X * 1 :=
      mul_le_mul_of_nonneg_left (norm_dyadicMean_le X f hf) (by positivity)
    _ ≤ 1 / X := by rw [mul_one]; exact div_le_div_of_nonneg_right hcomplex hx.le

theorem localBound : localBoundStatement := SmallPrimeIndependence.localBound

theorem fixedPrime : fixedPrimeStatement := SmallPrimeIndependence.fixedPrime

theorem independence : independenceStatement := SmallPrimeIndependence.independence

theorem independence_atTop : independenceAtTopStatement := by
  intro r b w conjugate hb hs hw
  refine Filter.tendsto_iff_seq_tendsto.mpr ?_
  intro X hX
  exact independence r b X (w ∘ X) conjugate hb hX
    (fun k i p hp hlarge ↦ hs (X k) i p hp hlarge)
    (fun i p hp ↦ (hw i p hp).comp hX)

end ComplexShiftLimits.Companion.SmallPrimeComparison
