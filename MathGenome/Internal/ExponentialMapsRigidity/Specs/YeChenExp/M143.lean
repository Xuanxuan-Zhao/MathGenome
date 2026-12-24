import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.M143

/-- The coefficient pulled back by multiplication by the complex scale. -/
noncomputable def scaledField (μ : ℂ → ℂ) (s z : ℂ) : ℂ :=
  μ (s * z) * (starRingEnd ℂ s / s)

/-- Proposition 14.3, radial exclusion. Positive real scales are included because
their phase factor is one. The filter may be the tail filter or any free ultrafilter. -/
def no_scaled_radial_limit_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
      ∀ (s : ℕ → ℂ), (∀ n, s n ≠ 0) → Tendsto s l (𝓝 0) →
        ∀ ω ∈ Base.T,
          ¬ Field.LocallyL1ConvergesOn l (fun _ => ({0} : Set ℂ)ᶜ) ({0} : Set ℂ)ᶜ
            (fun n => scaledField μ (s n)) (fun z => ω * (z / starRingEnd ℂ z))

/-- Proposition 14.3, constant exclusion on the plane. -/
def no_scaled_constant_limit_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
      ∀ (s : ℕ → ℂ), (∀ n, s n ≠ 0) → Tendsto s l (𝓝 0) →
        ∀ ω ∈ Base.T,
          ¬ Field.LocallyL1ConvergesOn l (fun _ => univ) univ
            (fun n => scaledField μ (s n)) (fun _ => ω)

/-- Proposition 14.3, exclusion of a local limit continuous and nonzero at zero. -/
def no_scaled_continuous_limit_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
      ∀ (s : ℕ → ℂ), (∀ n, s n ≠ 0) → Tendsto s l (𝓝 0) →
        ∀ (V : Set ℂ) (ν : ℂ → ℂ), V ∈ 𝓝 0 → ContinuousAt ν 0 → ν 0 ≠ 0 →
          ¬ Field.LocallyL1ConvergesOn l (fun _ => V) V
            (fun n => scaledField μ (s n)) ν

end Specs.YeChenExp.M143
