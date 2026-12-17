import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeRanges
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

namespace ComplexShiftLimits.Companion.PrimeRanges

open LocalUniformity (primesUpTo mem_primesUpTo)
open LocalUniformity.GramSpec (primeBand)
open PrimeRangesSpec

/-- The difference of prime prefixes contains exactly the primes in `(x, y]`. -/
theorem mem_primeInterval {x y : ℝ} {p : ℕ} :
    p ∈ primesUpTo y \ primesUpTo x ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  rw [Finset.mem_sdiff, mem_primesUpTo, mem_primesUpTo]
  constructor
  · rintro ⟨⟨hp, hpy⟩, h⟩
    exact ⟨hp, lt_of_not_ge fun hpx => h ⟨hp, hpx⟩, hpy⟩
  · rintro ⟨hp, hpx, hpy⟩
    exact ⟨⟨hp, hpy⟩, fun h => (not_le_of_gt hpx) h.2⟩

private theorem primeBand_eq_sdiff (x : ℝ) :
    primeBand x false true = primesUpTo (2 * x) \ primesUpTo x := by
  ext p
  rw [mem_primeInterval]
  simp only [primeBand, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte]
  rw [mem_primesUpTo]
  exact ⟨fun ⟨⟨hp, _⟩, hpx, hpy⟩ => ⟨hp, hpx, hpy⟩,
    fun ⟨hp, hpx, hpy⟩ => ⟨⟨hp, hpy⟩, hpx, hpy⟩⟩

theorem dyadicPrimeCount : dyadicPrimeCountStatement := by
  obtain ⟨c, C, hc, hC, h⟩ := OrdinaryV89.PrimeCounts.dyadicPrimesHalfOpen
  refine ⟨c, C, hc, hC, fun x hx => ?_⟩
  simpa only [primeBand_eq_sdiff] using h x hx

theorem reciprocalPrimeInterval : reciprocalPrimeIntervalStatement :=
  OrdinaryV89.PrimeCounts.reciprocalPrimeInterval

theorem weightedMertens : weightedMertensStatement := by
  obtain ⟨C, hC, h⟩ := OrdinaryV89.PrimeCounts.weightedMertens
  exact ⟨C, hC, fun x hx => h x ((by norm_num : (2 : ℝ) ≤ 3).trans hx)⟩

end ComplexShiftLimits.Companion.PrimeRanges
