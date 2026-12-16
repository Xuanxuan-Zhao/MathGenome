import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.PrimeIdeals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPrimeIdeals

namespace ShiftLimits.Analytic.PrimeIdeals

open LocalUniformity.Eisenstein

/-- There are `≫ T / log T` nonexcluded prime ideals with norm in `(c₀ T, T]`. -/
theorem prime_band_lower_bound : Spec.primeBandLowerBound := by
  intro S hFinite hPrime hAbove
  have hS : ValidExclusions ∅ S := by
    refine ⟨by simp, hFinite, hPrime, ?_⟩
    intro P hP₀ hP hDivides
    rcases hDivides with hTwo | hThree | ⟨I, hI, _⟩
    · exact hAbove P hP₀ hP (Or.inl hTwo)
    · exact hAbove P hP₀ hP (Or.inr hThree)
    · exact (Finset.notMem_empty I hI).elim
  have good_iff (P : NonzeroIdeal) (hP : P.val.IsPrime) :
      IsGood S P.val ↔ P.val ∉ S := by
    constructor
    · intro hGood hMem
      exact hGood P.val hMem le_rfl
    · intro hNotMem Q hQ hLe
      have hMax := (Residue.prime_residue P hP).1
      have hEq := hMax.eq_of_le (hPrime Q hQ).2.ne_top hLe
      exact hNotMem (hEq ▸ hQ)
  obtain ⟨c₀, K, T₀, hc₀, hc₀lt, hK, hT₀, hBound⟩ :=
    OrdinaryV89.SexticPrimeIdeals.prime_band_lower_bound ∅ S hS
  refine ⟨c₀, K, T₀, hc₀, hc₀lt, hK, hT₀, fun T hT => ?_⟩
  have hBand : OrdinaryV89.SexticPrimeIdeals.Spec.goodPrimeBand S c₀ T =
      {P : NonzeroIdeal | P.val.IsPrime ∧ P.val ∉ S ∧
        c₀ * T < (idealNorm P : ℝ) ∧ (idealNorm P : ℝ) ≤ T} := by
    ext P
    change (P.val.IsPrime ∧ IsGood S P.val ∧ _) ↔ (P.val.IsPrime ∧ P.val ∉ S ∧ _)
    exact and_congr_right fun hP => and_congr_left' (good_iff P hP)
  simpa only [hBand] using hBound T hT

end ShiftLimits.Analytic.PrimeIdeals
