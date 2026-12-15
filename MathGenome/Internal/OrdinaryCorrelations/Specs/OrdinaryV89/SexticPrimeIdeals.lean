import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace OrdinaryV89.SexticPrimeIdeals.Spec

open LocalUniformity.Eisenstein

/-- Good prime ideals in the real interval `(c₀ T, T]`. -/
def goodPrimeBand (S : Set (Ideal Integer)) (c₀ T : ℝ) : Set NonzeroIdeal :=
  {P | P.val.IsPrime ∧ IsGood S P.val ∧ c₀ * T < (idealNorm P : ℝ) ∧
    (idealNorm P : ℝ) ≤ T}

/-- Appendix B, Lemma B.5. -/
def primeBandLowerBound : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∃ c₀ K T₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < K ∧ 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        K * (T / Real.log T) ≤ (Nat.card (goodPrimeBand S c₀ T) : ℝ)

end OrdinaryV89.SexticPrimeIdeals.Spec
