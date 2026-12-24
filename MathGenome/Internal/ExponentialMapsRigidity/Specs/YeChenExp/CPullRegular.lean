import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter Set

namespace Specs.YeChenExp.CPullRegular

open Specs.YeChenExp.Field (LocallyL1ConvergesOn pullback)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)

/-- Local (L^1) continuity of pullback on the regular locus. On compact subsets
of this locus the integrable coefficients need no bound by one. -/
def pullback_locallyL1_on_regular_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O W : ι → Set ℂ) (D V : Set ℂ)
    (G : ι → ℂ → ℂ) (g : ℂ → ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ),
    HolomorphicConvergesOn l O D G g →
    IsOpen V → MapsTo g D V →
    LocallyL1ConvergesOn l W V ν μ →
    LocallyL1ConvergesOn l O {z ∈ D | deriv g z ≠ 0}
      (fun i => pullback (G i) (ν i)) (pullback g μ)

end Specs.YeChenExp.CPullRegular
