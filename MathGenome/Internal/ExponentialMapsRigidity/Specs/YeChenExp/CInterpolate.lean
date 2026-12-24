import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef

namespace Specs.YeChenExp.CInterpolate

open CChainDef (IsFiniteDomainChain IsChainInterpolation)

/-- Interpolation of a finite nested family by decreasing logarithmic conformal radius. -/
def exists_chainInterpolation_type : Prop :=
  ∀ {n : ℕ} (Ω : Fin (n + 1) → Set ℂ), IsFiniteDomainChain Ω →
    ∃ U : ℝ → Set ℂ, IsChainInterpolation Ω U

end Specs.YeChenExp.CInterpolate
