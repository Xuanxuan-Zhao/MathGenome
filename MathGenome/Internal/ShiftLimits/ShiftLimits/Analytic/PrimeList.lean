import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.PrimeList
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeList

open OrdinaryV89

namespace ShiftLimits.Analytic.PrimeList

theorem vector_support : PrimeListSpec.vectorSupportStatement := by
  intro Φ hΦ q χ P t hP p hp hout
  have hPpos : 0 < P := by linarith
  have hΦzero : Φ ((p : ℝ) / P) = 0 := by
    by_contra hne
    have hratio : (p : ℝ) / P < 3 :=
      (hΦ.2.2.1 (subset_tsupport Φ hne)).2
    exact hout ((LocalUniformity.mem_primesUpTo _ _).mpr
      ⟨hp, ((div_lt_iff₀ hPpos).mp hratio).le⟩)
  simp [LocalUniformity.GramSpec.primeVector, hΦzero]

theorem gram_entry : PrimeListSpec.gramEntryStatement := by
  intro Φ hΦ q _ χj χk P tj tk hP
  rw [MulChar.star_eq_inv]
  exact OrdinaryV89.gram_entry Φ hΦ χj χk P tj tk hP

theorem prime_gram : PrimeListSpec.primeGramStatement :=
  OrdinaryV89.PrimeList.prime_gram

theorem sparse_prime_list : PrimeListSpec.sparsePrimeListStatement :=
  OrdinaryV89.PrimeList.sparse_prime_list

end ShiftLimits.Analytic.PrimeList
