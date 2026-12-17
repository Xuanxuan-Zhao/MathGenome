import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BalancedColour
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FrequencySet
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealFourier

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace ArithmeticShiftLaws.BandDetectionSpec

open BalancedColour.Specs BinExperimentSpec FrequencySetSpec CoreSpec

noncomputable section
open Classical

def colourPrimes {P : Finset ℕ} {k : ℕ} (colour : P → Fin k) (i : Fin k) : Finset ℕ :=
  (Finset.univ.filter (fun p => colour p = i)).map ⟨Subtype.val, Subtype.val_injective⟩

def primeBand (Q : Finset ℕ) (N : ℕ) (a α : ℝ) : Finset ℕ :=
  Q.filter fun p => (N : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) ≤ (N : ℝ) ^ α

def bandMass (B : Finset ℕ) : ℝ := ∑ p ∈ B, 1 / (p : ℝ)

def bandCount (B : Finset ℕ) (m : ℕ) : ℝ := ((B.filter (· ∣ m)).card : ℝ)

def insertedMean (Q B : Finset ℕ) (Y : ℕ → ℝ) (t : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑' m, ((colourMass Q m).toReal * bandCount B m) •
    (Complex.exp ((t * Y m : ℝ) * Complex.I) * f (Real.log m))

def bandPolynomial (B : Finset ℕ) (y : ℕ → ℝ) (t v : ℝ) : ℂ :=
  ∑ p ∈ B, ((1 : ℝ) / p) • Complex.exp ((t * y p - v * Real.log p : ℝ) * Complex.I)

def jointCharacteristic (Q : Finset ℕ) (Y : ℕ → ℝ) (t v : ℝ) : ℂ :=
  ∑' m, (colourMass Q m).toReal •
    Complex.exp ((t * Y m - v * Real.log m : ℝ) * Complex.I)

def bandIntegral (Q B : Finset ℕ) (y : ℕ → ℝ) (Y : ℕ → ℝ)
    (t : ℝ) (f : ℝ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ v : ℝ,
    Specs.ArithmeticShiftLaws.RealFourier.transform f v *
      bandPolynomial B y t v * jointCharacteristic Q Y t v

/-- Any prescribed reciprocal mass is available in every colour for a fixed band. -/
def largeBandStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (α R C H : ℝ), 0 < α → α < 1 / 4 → 0 ≤ C → 0 < H →
    ∃ a : ℝ, 0 < a ∧ a < α ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ (D : Finset ℕ),
        (∀ p ∈ D, p.Prime ∧ p ≤ N) → bandMass D ≤ R →
        ∀ (colour : primePool N α D → Fin k),
          (∀ (i : Fin k) (x : ℝ), 1 ≤ x →
            |ColourBlock.Specs.discrepancy colour i (ColourBlock.Specs.initialWeight x)| ≤ C) →
          ∀ i, H ≤ bandMass (primeBand (colourPrimes colour i) N a α)

def countMomentsStatement : Prop :=
  ∀ (Q B : Finset ℕ), IsPrimeSet Q → B ⊆ Q →
    (∑' m, (colourMass Q m).toReal * bandCount B m) = bandMass B ∧
    (∑' m, (colourMass Q m).toReal * (bandCount B m - bandMass B) ^ 2) ≤ bandMass B

def insertionErrorStatement : Prop :=
  ∀ (Q B : Finset ℕ), IsPrimeSet Q → B ⊆ Q → 0 < bandMass B →
    ∀ (Y : ℕ → ℝ) (t : ℝ) (f : ℝ → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ‖(bandMass B)⁻¹ • insertedMean Q B Y t f - logTestMean Q Y t f‖ ≤
        (Real.sqrt (bandMass B))⁻¹

/-- Fourier inversion for the unnormalized count-weighted correlation. -/
def fourierIdentityStatement : Prop :=
  ∀ (P Q B : Finset ℕ), IsPrimeSet P → Q ⊆ P → B ⊆ Q →
    ∀ (d : ℕ) (labels : ℕ → EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d)) (η t : ℝ) (f : ℝ → ℂ),
      HasCompactSupport f → ContDiff ℝ 2 f → (∀ x, ‖f x‖ ≤ 1) →
      let y (p : ℕ) := ⟪u, labels p⟫_ℝ / η
      let Y := scaledContribution P labels u η
      bandIntegral Q B y Y t f = insertedMean Q B Y t f

/-- A positive correlation on the frequency set survives insertion of the band count. -/
def detectionStatement : Prop :=
  ∀ (P Q B : Finset ℕ), IsPrimeSet P → Q ⊆ P → B ⊆ Q →
    ∀ ε : ℝ, 0 < ε → (2 / ε) ^ 2 ≤ bandMass B →
    ∀ (d : ℕ) (labels : ℕ → EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d)) (η : ℝ) (E : Set ℝ) (f : ℝ → ℝ → ℂ),
      (∀ t ∈ E, HasCompactSupport (f t) ∧ ContDiff ℝ 2 (f t) ∧
        (∀ x, ‖f t x‖ ≤ 1) ∧ ε ≤ ‖logTestMean Q (scaledContribution P labels u η) t (f t)‖) →
      ∀ t ∈ E, (ε / 2) * bandMass B ≤
        ‖bandIntegral Q B (fun p => ⟪u, labels p⟫_ℝ / η)
          (scaledContribution P labels u η) t (f t)‖

end
end ArithmeticShiftLaws.BandDetectionSpec
