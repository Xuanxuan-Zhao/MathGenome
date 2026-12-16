import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.CubeWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortCube
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RealCube
import Batteries.Tactic.OpenPrivate

open LocalUniformity (ShortInterval)
open LocalUniformity.CubeSpec (cornerProduct intervalCubes)
open LocalUniformity.CubesSpec (integerCentreMean)
open OrdinaryV89 (ArithmeticSequence zeroExtend)
open OrdinaryV89.ShortCubeSpec (fullCubeMean)
open MeasureTheory
open scoped BigOperators

namespace ShiftLimits.CubeWindows

open CubeWindowsSpec
open private centre_sum_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MainProd

theorem translateWindow : translateWindowStatement := by
  intro s x H hH
  have hcount := congrArg Int.toNat (OrdinaryV89.CubeIntervals.integerCount x H hH)
  simp only [Int.toNat_natCast] at hcount
  dsimp only
  rw [← hcount]
  refine ⟨OrdinaryV89.CubeIntervals.translateCubes _ _,
    OrdinaryV89.CubeIntervals.cubeCount _ _, fun c ω => ⟨rfl, ?_⟩,
    fun c f => OrdinaryV89.CubeIntervals.translateCornerProduct s _ c f,
    OrdinaryV89.CubeIntervals.translateGowers _ _⟩
  exact OrdinaryV89.CubeIntervals.translateVertex s _ c ω

theorem unitCell : unitCellStatement := by
  intro s m b n x _ _ _ hn hlo hhi
  exact OrdinaryV89.CubeIntervals.unitCell s m b n x hn hlo hhi

theorem integerIntegral : integerIntegralStatement := by
  intro s m b hs hm hb K hK
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) K])]
  exact OrdinaryV89.CubeIntervals.integerIntegral s m b hs hm hb K hK

theorem realIntegral : realIntegralStatement := by
  intro s m b hs hm hb X hX
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  exact OrdinaryV89.CubeIntervals.realIntegral s m b hs hm hb X hX

private theorem sum_centres {α : Type*} [AddCommMonoid α] (X : ℝ) (hX : 0 ≤ X)
    (f : ℤ → α) :
    (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f (n : ℤ)) =
      ∑ n ∈ (ShortInterval.mk X X).integers, f n := by
  have hNat (n : ℕ) : n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ ↔
      X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    simp [Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)]
  have hInt (n : ℤ) : n ∈ (ShortInterval.mk X X).integers ↔
      X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    simp [ShortInterval.integers, Int.floor_lt, Int.le_floor, two_mul]
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    exact (hInt _).mpr (by simpa using (hNat n).mp hn)
  · intro n _ m _ hnm
    exact Int.ofNat_injective hnm
  · intro n hn
    have hn' := (hInt n).mp hn
    have hn₀ : 0 ≤ n := by exact_mod_cast hX.trans hn'.1.le
    have hnCast := Int.toNat_of_nonneg hn₀
    have hnReal : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hnCast
    exact ⟨n.toNat, (hNat _).mpr (by rwa [hnReal]), hnCast⟩

private theorem positive_cubes_eq (j H : ℕ) :
    intervalCubes j (OrdinaryV89.AffineCubeTransferSpec.translatedBlock 1 H) =
      LocalUniformity.CubeDataSpec.cubes j H := by
  simp only [OrdinaryV89.AffineCubeTransferSpec.translatedBlock,
    LocalUniformity.CubeDataSpec.cubes, Int.cast_one, sub_self]

theorem fullCubeMeanFormula : fullCubeMeanFormulaStatement := by
  intro j H g X hX
  rw [fullCubeMean, positive_cubes_eq]
  apply Finset.expect_congr rfl
  intro c hc
  apply congrArg (fun z : ℂ => z / (X : ℂ))
  exact (sum_centres X hX (fun n => cornerProduct
    (fun _ a => zeroExtend g (n + a)) c.1 c.2)).trans (centre_sum_eq hX g c hc)

theorem integerCentreMeanEq : integerCentreMeanEqStatement := by
  intro j H g X hX
  rw [integerCentreMean, fullCubeMean, positive_cubes_eq]
  apply congrArg Complex.re
  apply Finset.expect_congr rfl
  intro c _
  exact congrArg (fun z : ℂ => z / (X : ℂ))
    (sum_centres X hX (fun n => cornerProduct
      (fun _ a => zeroExtend g (n + a)) c.1 c.2)).symm

universe u v

theorem fullCubeLowerBound : fullCubeLowerBoundStatement.{u, v} := by
  intro N k d M B F hF
  exact OrdinaryV89.ShortCube.fullCubeLowerBound B F hF hF.1

theorem positiveIntegerCentres : positiveIntegerCentresStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨δ, X₁, H₁, hδ, h⟩ := OrdinaryV89.RealCube.positiveIntegerCentres B F hF η hη
  refine ⟨δ, max 1 X₁, max 2 H₁, hδ, le_max_left _ _, le_max_left _ _, ?_⟩
  intro g X H hg hX hH hHX hbias
  have hX₀ : 0 ≤ X := by linarith [(le_max_left 1 X₁).trans hX]
  have hH₀ : 0 ≤ H := by linarith [(le_max_left 2 H₁).trans hH]
  obtain ⟨L, hL, hdist, hmean⟩ :=
    h g X H hg ((le_max_right _ _).trans hX) ((le_max_right _ _).trans hH) hHX hbias
  refine ⟨L, ?_, hdist, (integerCentreMeanEq _ _ _ _ hX₀) ▸ hmean⟩
  rcases hL with hL | ⟨hf, hL⟩
  · exact Or.inl hL
  · refine Or.inr ⟨hf, hL.trans ?_⟩
    have hlo : (⌊H⌋₊ : ℝ) < H := by
      have hcast : (⌊H⌋₊ : ℤ) = ⌊H⌋ := by
        rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hH₀)]
      have hcast' : (⌊H⌋₊ : ℝ) = (⌊H⌋ : ℝ) := by exact_mod_cast hcast
      rw [hcast']
      exact sub_pos.mp hf
    apply le_antisymm
    · have hc := Nat.le_ceil H
      have hf' := Nat.lt_of_not_ge (fun hle : ⌈H⌉₊ ≤ ⌊H⌋₊ =>
        hlo.not_ge (hc.trans (Nat.cast_le.mpr hle)))
      exact hf'
    · exact Nat.ceil_le_floor_add_one H

end ShiftLimits.CubeWindows
