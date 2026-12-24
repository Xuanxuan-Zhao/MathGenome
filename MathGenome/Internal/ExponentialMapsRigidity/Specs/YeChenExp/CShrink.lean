import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

namespace Specs.YeChenExp.CShrink

open Filter CPuzzleDef Julia

/-- The conformal radii of the nested central pieces decrease to zero
when the singular value lies in the Julia set and its orbit avoids the boundary. -/
def centralRadius_tendsto_zero_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ → 0 ∈ J c → CentralOrbitAvoids c Γ →
    Antitone (centralRadius c Γ) ∧ Tendsto (centralRadius c Γ) atTop (nhds 0)

end Specs.YeChenExp.CShrink
