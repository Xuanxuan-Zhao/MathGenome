import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Crt
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSieve

open scoped BigOperators

namespace ShiftLimits.Classical.Crt

open OrdinaryV89

theorem euclideanStep : CrtSpec.EuclideanStep := ApCrt.euclideanStep

theorem bezout : CrtSpec.Bezout := ApCrt.bezout

theorem coprimeCancellation : CrtSpec.CoprimeCancellation := ApCrt.coprimeCancellation

theorem primeFactorization : CrtSpec.PrimeFactorization := ApCrt.primeFactorization

theorem bezoutSolution : CrtSpec.BezoutSolution := ApCrt.bezoutSolution

theorem coprimePairSolution : CrtSpec.CoprimePairSolution := by
  intro a b x y h
  obtain ⟨u, v, huv⟩ := bezout a b
  rw [h, Nat.cast_one] at huv
  exact ⟨u, v, huv, bezoutSolution a b u v x y huv⟩

theorem finiteCongruences : CrtSpec.FiniteCongruences := ApCrt.finiteCongruences

theorem coprimeCoordinates : CrtSpec.CoprimeCoordinates := ApCrt.coprimeCoordinates

theorem cofactorIdempotent : CrtSpec.CofactorIdempotent := ApCrt.cofactorIdempotent_sq

theorem primePowerUniform : CrtSpec.PrimePowerUniform := by
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  exact ApCrt.primePowerUniform n

abbrev omega : ℕ → ℕ := ApSieve.omega

noncomputable abbrev vonMangoldt : ArithmeticFunction ℝ := ApSieve.vonMangoldt

abbrev totient : ℕ → ℕ := ApSieve.totient

theorem moebiusPrimeProduct : CrtSpec.MoebiusPrimeProduct := ApSieve.moebiusPrimeProduct

theorem moebiusDivisorSum : CrtSpec.MoebiusDivisorSum := ApSieve.moebiusDivisorSum

theorem memSquareDivisors : CrtSpec.MemSquareDivisors := by
  intro n hn d
  simp only [OrdinaryV89.ApSieveSpec.squareDivisors, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨And.right, fun h => ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans h, hn.ne'⟩, h⟩⟩

theorem moebiusSquareDivisorSum : CrtSpec.MoebiusSquareDivisorSum :=
  ApSieve.moebiusSquareDivisorSum

theorem moebiusLiouville : CrtSpec.MoebiusLiouville := ApSieve.moebiusLiouville

theorem moebiusSquarefreeIndicator : CrtSpec.MoebiusSquarefreeIndicator := by
  intro n hn
  rw [moebiusLiouville n hn, moebiusSquareDivisorSum n hn]

theorem moebiusConvolutionInverse : CrtSpec.MoebiusConvolutionInverse :=
  ApSieve.moebiusConvolutionInverse

theorem divisorInversion : CrtSpec.DivisorInversion := ApSieve.downwardInversion

theorem multipleInversion : CrtSpec.MultipleInversion := ApSieve.upwardInversion

theorem finiteSupportMultipleInversion : CrtSpec.FiniteSupportMultipleInversion := by
  intro R _ s a A ha hA d hd
  let N := s.sup id
  have haBound : ∀ c > N, a c = 0 := by
    intro c hc
    have hcpos : 0 < c := lt_of_le_of_lt (Nat.zero_le _) hc
    exact ha c hcpos (fun hm => (not_le_of_gt hc) (Finset.le_sup (f := id) hm))
  have hABound b (hb : 0 < b) :
      A b = ∑ c ∈ OrdinaryV89.ApSieveSpec.multiplesUpTo N b, a c := by
    rw [hA b hb]
    apply Finset.sum_subset
    · intro c hc
      obtain ⟨hm, hpos, hdiv⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos, Finset.le_sup (f := id) hm⟩, hdiv⟩
    · intro c hc hnot
      obtain ⟨hrange, hdiv⟩ := Finset.mem_filter.mp hc
      have hpos : 0 < c := (Finset.mem_Icc.mp hrange).1
      exact ha c hpos fun hm => hnot (Finset.mem_filter.mpr ⟨hm, hpos, hdiv⟩)
  rw [multipleInversion N a A haBound hABound d hd]
  symm
  calc
    _ = ∑ b ∈ OrdinaryV89.ApSieveSpec.multiplesUpTo N d,
        if 0 < b ∧ d ∣ b then (ArithmeticFunction.moebius (b / d) : R) * A b else 0 := by
      apply finsum_eq_sum_of_support_subset
      intro b hsupport
      by_cases hb : 0 < b ∧ d ∣ b
      · have hle : b ≤ N := by
          by_contra! hgt
          have hz : A b = 0 := by
            rw [hABound b hb.1]
            apply Finset.sum_eq_zero
            intro c hc
            obtain ⟨hrange, hdiv⟩ := Finset.mem_filter.mp hc
            obtain ⟨hcpos, hcle⟩ := Finset.mem_Icc.mp hrange
            exact ((Nat.le_of_dvd hcpos hdiv).not_gt (hcle.trans_lt hgt)).elim
          exact hsupport (by simp [hb, hz])
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, hle⟩, hb.2⟩
      · exact (hsupport (ite_eq_right hb)).elim
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hrange, hdiv⟩ := Finset.mem_filter.mp hb
      exact ite_eq_left ⟨(Finset.mem_Icc.mp hrange).1, hdiv⟩

theorem vonMangoldtValues : CrtSpec.VonMangoldtValues := ApSieve.vonMangoldtValues

theorem vonMangoldtDivisorSum : CrtSpec.VonMangoldtDivisorSum :=
  fun n hn => (ApSieve.logDivisorSum n hn).symm

theorem totientCardUnits : CrtSpec.TotientCardUnits :=
  fun q hq => (ApSieve.totientCardUnits q hq).symm

theorem totientProduct : CrtSpec.TotientProduct := ApSieve.totientProduct

end ShiftLimits.Classical.Crt
