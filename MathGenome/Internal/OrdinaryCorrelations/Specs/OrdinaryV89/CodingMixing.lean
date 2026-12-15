import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDispersion
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingOverlap

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingMixingSpec

open CodingModelSpec CodingDrawsSpec CodingHitsSpec CodingPosteriorSpec CodingDispersionSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The joint law of the dilated sample and the independent marks. -/
def law (Q : PrefixData Ω) (H : ℕ) (C D : ℝ) (b : ℕ) :=
  (sampleLaw Q H b).prod (marksLaw H C D)

/-- The marked posterior mass of the auxiliary choices satisfying a hit test. -/
def mass (Q : PrefixData Ω) (H : ℕ) (C D : ℝ) (b : ℕ) (F : Finset ℤ)
    (test : ℕ → ProfiniteInt → ℝ) (t : Ω × Marks H C) : ℝ :=
  ∑ d ∈ auxiliaryFactors H, (posterior Q H b t.1 d).toReal *
    offOriginWeight H C D b d (Q.z t.1) F t.2 * test d (Q.z t.1)

/-- The supremum is evaluated at the realized sample and marks. -/
def adaptiveMass (Q : PrefixData Ω) (H : ℕ) (C D : ℝ) (b : ℕ) (F : Finset ℤ)
    (h : ℤ) (t : Ω × Marks H C) : ℝ := by
  classical
  exact ⨆ J : {J : Finset (PoolPrime H C) //
      J ⊆ eligiblePrimes H C b ∧ (J.card : ℝ) ≤ logHeight H ^ 2},
    mass Q H C D b F (fun d z =>
      if (CodingHitsSpec.hitPrimes H C b d z h ∩ J.val).Nonempty then 1 else 0) t

def weightMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        (∫ t, originWeight H C D b (Q.z t.1) t.2 *
          |mass Q H C D b F (fun _ _ => 1) t - 1| ∂law Q H C D b) ≤ ε

def adaptiveMixingStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        (∫ t, originWeight H C D b (Q.z t.1) t.2 *
          adaptiveMass Q H C D b F h t ∂law Q H C D b) ≤ ε

def adaptiveSecondMomentStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ h ∈ F.erase 0, ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : PrefixModel Ω) (b : ℕ),
        AdmissibleMultiplier H C b →
        let Q := P.toPrefixData
        (∫ t, (Good Q H b c).indicator (fun _ => (1 : ℝ)) t.1 *
          originWeight H C D b (Q.z t.1) t.2 *
          ∑ p ∈ eligiblePrimes H C b,
            (mass Q H C D b F (fun d z =>
              if p ∈ CodingHitsSpec.hitPrimes H C b d z h then 1 else 0) t) ^ 2
          ∂law Q H C D b) ≤ ε * logHeight H ^ (-2 : ℝ)

end
end OrdinaryV89.CodingMixingSpec
