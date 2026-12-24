import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MNoRadialLimit

/-- The radial exclusion of Proposition 14.3 at positive real scales.
The filter can be the ordinary tail filter or the filter of a free ultrafilter. -/
def no_radial_limit_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
      ∀ (s : ℕ → ℝ), (∀ n, 0 < s n) → Tendsto s l (𝓝 0) →
        ∀ ω : ℂ, ω ∈ Base.T →
          ¬ Field.LocallyL1ConvergesOn l (fun _ => ({0} : Set ℂ)ᶜ) ({0} : Set ℂ)ᶜ
            (fun n z => μ ((s n : ℂ) * z)) (fun z => ω * (z / starRingEnd ℂ z))

end Specs.YeChenExp.MNoRadialLimit
