import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M164
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M164TailDerivative
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRadialDecay

open Filter Set
open scoped Topology

namespace YeChenExp

/-- Proposition 16.4. The derivative at a single effective cutoff tends to zero
along the chosen radius and stays at least one half on a tail of that radius. -/
theorem source_no_forbidden_cap : Specs.YeChenExp.M164.source_no_forbidden_cap_type := by
  intro c μ Γ U r m H G₀ hCap
  obtain ⟨ξ₀, hξ₀, s, hs, hs₁, hG₀, hUnivalent, hDisjoint⟩ := hCap.2.2
  obtain ⟨I, ρ₀, hI, hSector, ξ, hξ, hBound, _, _, _, _, hDecayAt, hq⟩ :=
    source_cap_radial_decay c μ Γ U r m H G₀ hCap ξ₀ hξ₀ s hs hs₁ hUnivalent hDisjoint
  obtain ⟨δ, _, ρ₁, hρ₁, hEffective, hLag, hDerivative⟩ :=
    source_cap_tail_derivative c μ Γ U r m H G₀ hCap ξ₀ hξ₀ s hs hs₁ hG₀
      hUnivalent hDisjoint I ρ₀ hI hSector ξ hξ hBound hq
  let a := Specs.YeChenExp.MRescale.cutoffTime c r (δ : ℝ)
  obtain ⟨_, _, _, _, _, _, _, hLimit, _⟩ := hDecayAt a hEffective hLag
  have hNear : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ico ρ₁ 1 := Ico_mem_nhdsLT hρ₁.2
  have hHalf : (1 : ℝ) / 2 ≤ 0 :=
    ge_of_tendsto hLimit (hNear.mono hDerivative)
  norm_num at hHalf

end YeChenExp
