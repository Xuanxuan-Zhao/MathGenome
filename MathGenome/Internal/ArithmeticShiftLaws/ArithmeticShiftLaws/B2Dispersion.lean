import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B2Dispersion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PosteriorDispersion

open Filter MeasureTheory
open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.B2Dispersion

open B2DispersionSpecs BScores
open OrdinaryV89
open ComplexShiftLimits.Companion

universe u

private theorem weight_eq_zero_of_not_mem {Ω : Type u} [MeasurableSpace Ω]
    (Q : CodingModelSpec.PrefixData Ω) {H b : ℕ} {y : Ω} {d : ℕ}
    (hd : d ∉ auxiliaryFactors H) : weight Q H b y d = 0 := by
  simp [weight, BScoresSpecs.weightValue, DivisorPosteriorDataSpec.weight,
    CodingPosteriorSpec.weight, hd]

theorem posteriorFormula : posteriorFormulaStatement.{u} := by
  classical
  intro Ω _ Q H b y mass d
  have hmass (e : ℕ) : weight Q H b y e = mass e := by
    by_cases he : 0 < e
    · let : NeZero e := ⟨he.ne'⟩
      simpa only [mass, dite_eq_left he] using weightFormula Q H b y e
    · have he' : e ∉ auxiliaryFactors H := fun h =>
        he (Nat.pos_of_ne_zero ((auxiliaryFactor H e).mp h).1.ne_zero)
      rw [weight_eq_zero_of_not_mem Q he']
      simp [mass, he]
  change (∑ e ∈ auxiliaryFactors H, weight Q H b y e)⁻¹ * weight Q H b y d =
    (∑ e ∈ auxiliaryFactors H, mass e)⁻¹ * mass d
  simp only [hmass]

theorem dispersion : dispersionStatement.{u} := by
  obtain ⟨c, hc, hdispersion⟩ := PosteriorDispersion.dispersion.{u}
  refine ⟨c, hc, ?_⟩
  intro D₀ C₀ hD hC ε hε
  filter_upwards [hdispersion D₀ C₀ hD hC ε hε, CodingBins.separatedPrimes C₀ D₀ hD hC ∅,
    CodingBins.validDraws C₀ D₀ hD hC] with H hdisp hseparated hdraws
  intro Ω _ P b hb
  obtain ⟨hprob, hmeas, htotal, hrect, hgood, hsmall, hread, hhit, hindep⟩ := hdisp P b hb
  have hpool := (CodingPosterior.poolIndependence P H C₀ b hb
    hseparated.1 hdraws.2.2.1).1
  refine ⟨hprob, hmeas, htotal, hrect, hgood, hsmall, ?_, hread, hhit, hpool, hindep⟩
  intro y hy d
  by_cases hd : d ∈ auxiliaryFactors H
  · exact hy d hd
  · change (totalWeight P.toPrefixData H b y)⁻¹ * weight P.toPrefixData H b y d ≤ _
    rw [weight_eq_zero_of_not_mem P.toPrefixData hd, mul_zero]
    exact zero_le

end ArithmeticShiftLaws.B2Dispersion
