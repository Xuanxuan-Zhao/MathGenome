import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCenterEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open Filter MeasureTheory

namespace OrdinaryV89.CodingEnergySpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingDrawsSpec
  CodingSelectionsSpec CodingPosteriorSpec CodingCenterEnergySpec CodingScaleSpec

noncomputable section

universe v

/-- The left side of (key), with independent draws in the temporary units. -/
def chargedMean {Ω : Type v} [MeasurableSpace Ω] {Q : PrefixModel Ω}
    (O : Observable Q) (ρ : ProfiniteInt → ℝ) (H : ℕ) (C D : ℝ) (b : ℕ+) : ℝ :=
  ∫ X, chargedEnergy O H C D b (positiveScale X.2.1) ρ X.1 X.2.2.1 X.2.2.2
    ∂sampleLaw Q H C D

/-- Theorem 6.1. The seed is given in the original units. The rescaled
model expresses the same draw from the seed prefix in temporary units. -/
def energyStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {η : ℝ} (s : Seed O η),
    ∃ Q : PrefixModel Ω, Rescales P Q s.T₀.val s.T₀.property ∧
      ∃ O' : Observable Q, O'.V = O.V ∧ O'.χ = O.χ ∧
        (∀ i, letter O' i = letter O i) ∧
        ∀ C D : ℝ, 1 < D → D + 20 < C →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ b : ℕ+,
            AdmissibleMultiplier H C b.val →
              chargedMean O' s.rho H C D b ≤ 6 * η + ε

end

end OrdinaryV89.CodingEnergySpec
