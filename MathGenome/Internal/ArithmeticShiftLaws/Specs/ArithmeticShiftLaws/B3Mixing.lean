import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.B3MixingSpecs

open BScoresSpecs
open BPrefixModelSpecs (prefixModelValue)

universe u

/-- Equation (unbias), pointwise in the residue of the upper sample. -/
def unbiasedWeightsStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), allowedParametersValue C D →
    ∀ᶠ H : ℕ in atTop, ∀ (b d : ℕ), admissibleMultiplierValue H C b →
      d ∈ auxiliaryFactorsValue H → ∀ z : ResidueSpecs.profiniteIntValue,
        (∫ w, originWeightValue H C D b z w ∂marksLawValue H C D) = 1 ∧
        (∫ w, originWeightValue H C D b z w * offOriginWeightValue H C D b d z F w
          ∂marksLawValue H C D) = 1

/-- Tilting the marks at a fixed auxiliary factor preserves the law of the
entire upper sample, as tested on every measurable sample event. -/
def preservesSampleMarginalStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), allowedParametersValue C D →
    ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : prefixModelValue Ω) (b d : ℕ),
        admissibleMultiplierValue H C b → d ∈ auxiliaryFactorsValue H →
        ∀ s : Set Ω, MeasurableSet s →
          let Q := P.toPrefixData
          let μ := scaledLawValue Q b d
          (∫ t, s.indicator (fun _ => (1 : ℝ)) t.1 *
            (originWeightValue H C D b (Q.z t.1) t.2 *
              offOriginWeightValue H C D b d (Q.z t.1) F t.2)
            ∂μ.prod (marksLawValue H C D)) = μ.real s

/-- Equation (mw). For each tolerance the height is uniform in admissible b. -/
def weightMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), allowedParametersValue C D →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : prefixModelValue Ω) (b : ℕ),
        admissibleMultiplierValue H C b →
        let Q := P.toPrefixData
        let μ := (sampleLawValue Q H b).prod (marksLawValue H C D)
        (∫ t, originWeightValue H C D b (Q.z t.1) t.2 *
          |(∑ d ∈ auxiliaryFactorsValue H, (posteriorValue Q H b t.1 d).toReal *
            offOriginWeightValue H C D b d (Q.z t.1) F t.2) - 1| ∂μ) ≤ ε

/-- Equation (mi). The supremum is evaluated at each realized sample and marks. -/
def adaptiveMixingStatement : Prop := by
  classical
  exact
    ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C D : ℝ),
      allowedParametersValue C D →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : prefixModelValue Ω) (b : ℕ),
          admissibleMultiplierValue H C b →
          let Q := P.toPrefixData
          let μ := (sampleLawValue Q H b).prod (marksLawValue H C D)
          (∫ t, originWeightValue H C D b (Q.z t.1) t.2 *
            (⨆ J : {J : Finset (poolPrimeValue H C) //
                J ⊆ eligiblePrimesValue H C b ∧ (J.card : ℝ) ≤ logHeightValue H ^ 2},
              ∑ d ∈ auxiliaryFactorsValue H, (posteriorValue Q H b t.1 d).toReal *
                offOriginWeightValue H C D b d (Q.z t.1) F t.2 *
                (if (hitPrimesValue H C b d (Q.z t.1) h ∩ J.val).Nonempty then 1 else 0))
            ∂μ) ≤ ε

end ArithmeticShiftLaws.B3MixingSpecs
