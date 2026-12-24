import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef

open Set MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.CTruncatedBall

open Base (T unitDisk planeArea)
open Geometry (hyperbolicBall)
open CChainDef (IsChainDomain chainChart chainPoissonKernel)
open CTruncDef (centeredGreen chainTruncatedDisk)

/-- The local ball estimate of Appendix C.3. At each admissible chain time the
current domain satisfies `IsChainDomain`. The constants are uniform over those
domains, the truncation radii and the boundary directions. -/
def chainTruncatedBall_type : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧
      ∀ (U : ℝ → Set ℂ) (K r : ℝ), IsChainDomain (U K) → 0 < r →
        ∀ x ∈ U K, r ≤ ‖x‖ → centeredGreen (U K) x ≤ ENNReal.ofReal M →
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
            let B := chainChart U K '' hyperbolicBall (U K) x (ENNReal.ofReal ρ)
            B ⊆ unitDisk \ chainTruncatedDisk U r K ∧
              ∀ ξ : T,
                ENNReal.ofReal (c * ρ ^ 2 * (centeredGreen (U K) x).toReal *
                    chainPoissonKernel (chainChart U K x) ξ.val) ≤
                  ∫⁻ u in B, ENNReal.ofReal ((‖u - ξ.val‖ ^ 2)⁻¹) ∂planeArea

end Specs.YeChenExp.CTruncatedBall
