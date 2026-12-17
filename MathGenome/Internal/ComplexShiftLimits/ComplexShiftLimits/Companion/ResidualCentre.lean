import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ResidualCentre
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CommonCentre
import Batteries.Tactic.OpenPrivate

open Filter Finset ShiftLimits
open scoped Topology BigOperators

namespace ComplexShiftLimits.Companion.ResidualCentre

open ResidualCentreSpec

private theorem annulusAverage_eq_sum {E : Type*} [RCLike E] (X : ℕ) (b : ℕ → E) :
    annulusAverage X b = (∑ n ∈ Ioc X (2 * X), b n) / (X : E) := by
  have hcard : (Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
  simp only [annulusAverage, LocalUniformity.finiteAverage, expect_eq_sum_div_card, hcard]

private theorem modelError_eq (select : AnalyticDataSpec.TieRule) (s m : ℕ) :
    modelError select s m = ModelErrorSpec.delta select s m := by
  unfold modelError ModelErrorSpec.delta
  simp only [annulusAverage_eq_sum]
  rfl

private theorem annulusMean_eq (X : ℕ) (b : ℕ → ℂ) :
    SmallPrimeModel.intervalMean (X : ℝ) b = annulusAverage X b := by
  have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * X)
  simp only [SmallPrimeModel.intervalMean, hfloor, Nat.floor_natCast, annulusAverage_eq_sum,
    Complex.ofReal_natCast]

private theorem annulusCube_eq (s m X : ℕ) (b : OrdinaryV89.ArithmeticSequence) :
    OrdinaryV89.dyadicCubeAverage s m b (X : ℝ) =
      annulusAverage X (CubeWindowsSpec.aValue s m b) := by
  have hfloor : ⌊2 * (X : ℝ)⌋₊ = 2 * X := by
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 * X)
  simp only [OrdinaryV89.dyadicCubeAverage, hfloor, Nat.floor_natCast, annulusAverage_eq_sum]
  rfl

open private norm_prefix_mean word_nonneg word_le norm_centered_le
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.CommonCentre

private theorem prefixLimsup_le_two (s m : ℕ) (hs : 0 < s) (N : ℕ → ℕ) (a : ℕ → Phase)
    (t : ℝ) :
    limsup (fun j ↦ Mixing.CommonCentreSpec.prefixCubeAverage s m
      (fun n ↦ (a j).toArithmeticSequence n -
        Phase.mean (N j) (a j).toArithmeticSequence) t (N j)) atTop ≤ 2 := by
  let b j n := (a j).toArithmeticSequence n - Phase.mean (N j) (a j).toArithmeticSequence
  let I j := Icc 1 (NonzeroModelSpec.scale t (N j))
  change limsup (fun j ↦ 𝔼 n ∈ I j, OrdinaryV89.A s m (b j) n) atTop ≤ 2
  apply limsup_le_of_le
  · exact IsCoboundedUnder.of_frequently_ge
      (Frequently.of_forall fun j ↦ expect_nonneg fun n _ ↦ word_nonneg hs (b j) n)
  · apply Eventually.of_forall
    intro j
    by_cases h : (I j).Nonempty
    · exact expect_le h fun n _ ↦ word_le hs (b j) n (by norm_num)
        (norm_centered_le (a j) (norm_prefix_mean (N j) (a j)))
    · rw [not_nonempty_iff_eq_empty.mp h, expect_empty]
      norm_num

theorem residualCentre : residualCentreStatement := by
  simp only [residualCentreStatement, modelError_eq]
  intro select hselect s hs
  have hrule : ModelErrorSpec.IsTieRule select := hselect
  have hann := Mixing.Annulus.centred_bound select hrule s hs
  have hcommon := Mixing.CommonCentre.common_centre select hrule s hs
  obtain ⟨D, hD, heD, hAnn⟩ := hann
  obtain ⟨C, K, hC, hK, heC, hCommon⟩ := hcommon
  let e (m : ℕ) := ModelErrorSpec.delta select s m + (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)
  have he (m : ℕ) (hm : 1 ≤ m) : 0 ≤ e m := by
    have h₀ := (ModelError.delta_finite_nonnegative select hrule s m hs hm).2
    exact add_nonneg h₀ (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hlim : Tendsto (fun m ↦ (C + D) * e m) atTop (𝓝 0) := by
    simpa only [add_mul, zero_add, e] using heC.add heD
  refine ⟨C + D, K, add_pos hC hD, hK, hlim, ?_⟩
  intro N a ha
  obtain ⟨hScales, hPrefix⟩ := hCommon N a ha
  constructor
  · intro α hα
    obtain ⟨hSub, hCentre⟩ := hScales α hα
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have h := hAnn N a α hα ha m hm
      simp only [annulusCube_eq, annulusMean_eq, NonzeroModelSpec.scale] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (he m hm))
    · intro η hη l r hlr
      obtain ⟨hQuant, hZero⟩ := hSub η hη l r hlr
      simp only [Mixing.CommonCentreSpec.subintervalMean, annulusMean_eq,
        NonzeroModelSpec.scale] at hQuant hZero
      refine ⟨?_, hZero⟩
      intro m hm
      refine (hQuant m hm).trans (div_le_div_of_nonneg_right ?_ hη.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (he m hm)) hK.le
    · simpa only [annulusMean_eq, NonzeroModelSpec.scale] using hCentre
  · intro m hm
    let F (t : {t : ℝ // 0 < t}) := limsup (fun j ↦
      Mixing.CommonCentreSpec.prefixCubeAverage s m
        (fun n ↦ (a j).toArithmeticSequence n -
          Phase.mean (N j) (a j).toArithmeticSequence) t (N j)) atTop
    have hF : BddAbove (Set.range F) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact prefixLimsup_le_two s m (by omega) N a t
    change (⨆ t, F t) ≤ (C + D) * e m
    apply ciSup_le
    intro t
    exact (le_ciSup hF t).trans ((hPrefix m hm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (he m hm)))

end ComplexShiftLimits.Companion.ResidualCentre
