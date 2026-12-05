import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszNecessity

open Filter MeasureTheory
open scoped ENNReal FourierTransform NNReal SchwartzMap Topology

namespace FourierAN06.Oscillatory.BochnerRieszMeansSpec

open BochnerRieszSpec (Space)
noncomputable section

abbrev Radius := {R : ℝ // 0 < R}

abbrev ComplexLp (n : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Space n))

def actionType : Type := {n : ℕ} → ℝ → Radius → 𝓢(Space n, ℂ) → Space n → ℂ

/-- The integral inverse Fourier transform of the rescaled symbol times the Fourier input. -/
noncomputable def action : actionType := fun {_} δ R f =>
  𝓕⁻ (fun ξ => BochnerRieszSpec.multiplier δ ((R : ℝ)⁻¹ • ξ) * 𝓕 (f : _ → ℂ) ξ)

def threshold (n : ℕ) : ℝ := ((n : ℝ) - 1) / (2 * ((n : ℝ) + 1))

def criticalIndex (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  (n : ℝ) * |(p⁻¹).toReal - 1 / 2| - 1 / 2

/-- Agreement on the Schwartz class and a single bound for every positive radius. -/
def UniformRealization {n : ℕ} (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : Radius → ComplexLp n p →L[ℂ] ComplexLp n p) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ R, ‖B R‖ ≤ C) ∧
    ∀ R (f : 𝓢(Space n, ℂ)), (B R (f.toLp p volume) : Space n → ℂ) =ᵐ[volume] action δ R f

def boundedness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ : ℝ), threshold n < δ → ∀ (p : ℝ≥0∞) (hp : 1 ≤ p),
    letI : Fact (1 ≤ p) := ⟨hp⟩
    (∃ B, UniformRealization (n := n) δ p B) ↔ criticalIndex n p < δ

def failureAtUnitRadius : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ : ℝ), threshold n < δ → ∀ (p : ℝ≥0∞), 1 ≤ p →
    δ ≤ criticalIndex n p →
    ¬ ∃ C : ℝ≥0, ∀ f : 𝓢(Space n, ℂ),
      eLpNorm (action δ ⟨1, zero_lt_one⟩ f) p volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : Space n → ℂ) p volume

def convergence : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (δ : ℝ), threshold n < δ →
    ∀ (p : ℝ≥0∞) (hp : 1 ≤ p), p < ∞ → criticalIndex n p < δ →
      letI : Fact (1 ≤ p) := ⟨hp⟩
      ∀ B, UniformRealization (n := n) δ p B →
        ∀ f : ComplexLp n p, Tendsto (fun R => B R f) atTop (𝓝 f)

end
end FourierAN06.Oscillatory.BochnerRieszMeansSpec
