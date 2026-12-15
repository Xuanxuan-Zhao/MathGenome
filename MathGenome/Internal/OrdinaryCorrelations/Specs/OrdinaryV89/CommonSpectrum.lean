import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSpectrum

open Filter MeasureTheory Set LocalUniformity

namespace OrdinaryV89.CommonSpectrumSpec

open SpecdefSpec SpScaleSpec Loc8Spec SpDivideSpec LocalUniformity.CommonSpectrumSpec

noncomputable section

/-- Proposition 8.1 with the ordinary transfer width fixed at `delta0`.
The structural exponents precede the model, weights, moving scales and input loss.
Frequent occurrence along the natural numbers gives the retained subsequence. -/
def commonSpectrumStatement.{u,v} : Prop :=
  ∀ (D k : ℕ), 1 ≤ D → 1 ≤ k →
    ∃ (bg : ℝ) (C C₁ : ℕ), 2 ≤ bg ∧ 2 ≤ C ∧ 2 ≤ C₁ ∧
    ∀ (Cpieces : ℝ), (C : ℝ) ≤ Cpieces →
    ∀ (r : ℕ), r ≤ D →
    ∀ (G : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold G k)
      (basis : AdaptedIntegralBasis M r) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable basis F →
    ∀ (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)),
      bg + 2 ≤ b →
      IsTerminalWeightData atTop a b B s second X P ν →
      IsTerminalScale atTop B X Y h →
    ∀ (ρ α : ℕ → ArithmeticSequence),
      (∀ᶠ i in atTop, OneBounded (ρ i) ∧
        PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
    ∀ (proportional : Bool) (lo hi c : ℝ), 0 < lo → lo ≤ hi → 0 < c →
      let W := fun i => terminalWeight (X i) (P i) (ν i) s b B second
      (∀ᶠ i in atTop, (spectralEnvelope c (X i))⁻¹ ≤
        ∫ y in Icc (lo * Y i) (hi * Y i),
          hullCorrelation F (W i) (ρ i) (movingWindow proportional (Y i) (h i) y) / y) →
      ∃ (c' lo' hi' lengthLo lengthHi error : ℝ),
        c ≤ c' ∧ 0 < lo' ∧ lo' ≤ hi' ∧ 0 < lengthLo ∧ lengthLo ≤ lengthHi ∧
        0 < error ∧ ∃ᶠ i in atTop,
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope c' (X i))
            lo' hi' lengthLo lengthHi error Cpieces C₁ (W i) (ρ i)


end

end OrdinaryV89.CommonSpectrumSpec
