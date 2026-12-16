import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandMass

open LocalUniformity
open OrdinaryV89
open OrdinaryV89.TransferDataSpec hiding TerminalParameters

namespace ShiftLimits.Analytic.TwoBandsSpec

/-- The two bands in the terminal long average of §36.2.
The constants are uniform over the moving scales, modulus, coefficients and
samples. A list indexed by `Fin J` enumerates the union of the samples, each
one-separated within its character and selected using the first band. -/
def twoBandsStatement : Prop :=
  ∀ (t : TerminalParameters), IsAdmissible t → ∀ E : ℝ, 0 ≤ E →
    ∃ K X₀ : ℝ, 0 < K ∧ 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        Disjoint (band t X 0) (band t X 1) ∧
        Real.log (t.B₁ / t.b₁) / 2 ≤ mass t X 0 ∧
        Real.log (t.B / t.b₂) / 2 ≤ mass t X 1 ∧
        0 < mass t X 0 ∧ 0 < mass t X 1 ∧
        ∀ Y : ℝ, L X ^ (-E) ≤ Y / X → Y / X ≤ L X ^ E →
          ∀ (Q : ℕ) [NeZero Q], (Q : ℝ) ≤ L X ^ t.C →
            ∀ a : LocalUniformity.ArithmeticSequence, TerminalDataSpec.PrimeCoefficientsBounded a →
              BandMassSpec.jointMass t X Y a Q ≤ K ∧
              BandMassSpec.jointMass t X Y a Q / (mass t X 0 * mass t X 1) ≤ K ∧
              ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ),
                (∀ j, v j ∈ exceptionalFrequencies t X Y a (χ j)) →
                (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |v j - v k|) →
                (J : ℝ) ≤ K * primeMin t X ^ (2 * ν₀) ∧
                (J : ℝ) * primeMin t X ^ (-2 * ν₀) ≤ BandEnergySpec.energy t X 0 a χ v ∧
                ∀ i : Fin 2,
                  BandEnergySpec.energy t X i a χ v ≤
                    K * (1 + (J : ℝ) * L X * primeMin t X ^ (-8 * rho0)) ∧
                  BandEnergySpec.energy t X i a χ v ≤ K

end ShiftLimits.Analytic.TwoBandsSpec
