import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLogArea
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialWeight

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace YeChenII.HiRadialMeanSpec

open DiskSpec HiRadialWeightSpec

def univalentDisk_omits_point_type : Prop :=
  ∀ g : ℂ → ℂ, UnivalentOn unitDisk g → ∃ y : ℂ, y ∉ g '' unitDisk

/-- The logarithmic branch has an almost everywhere finite radial limit, with
convergence in angular L¹. The norm integral uses unnormalized angle measure. -/
def logBranchRadialLimit_type : Prop :=
  ∀ (g L : ℂ → ℂ) (y : ℂ), UnivalentOn unitDisk g → y ∉ g '' unitDisk →
    HolomorphicOn unitDisk L → (∀ z ∈ unitDisk, Complex.exp (L z) = g z - y) →
    ∃ Lstar : ℝ → ℂ,
      (∀ᵐ θ : ℝ ∂volume, Tendsto (fun t => L (radialPoint t θ)) (𝓝[<] 1) (𝓝 (Lstar θ))) ∧
      IntegrableOn Lstar (Ioc 0 (2 * π)) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn
        (fun θ => ‖L (radialPoint t θ) - Lstar θ‖) (Ioc 0 (2 * π))) ∧
      Tendsto (fun t => ∫ θ in Ioc 0 (2 * π), ‖L (radialPoint t θ) - Lstar θ‖)
        (𝓝[<] 1) (𝓝 0)

/-- One set of radial boundary values gives the logarithmic mean for every
omitted finite point, with angle measure normalized to mass one. -/
def univalentRadialMean_type : Prop :=
  ∀ g : ℂ → ℂ, UnivalentOn unitDisk g →
    ∃ gstar : ℝ → ℂ,
      (∀ᵐ θ : ℝ ∂volume, gstar θ ∈ frontier (g '' unitDisk) ∧
        Tendsto (fun t => g (radialPoint t θ)) (𝓝[<] 1) (𝓝 (gstar θ))) ∧
      ∀ y : ℂ, y ∉ g '' unitDisk →
        (∀ᵐ θ : ℝ ∂volume, gstar θ ≠ y) ∧
        IntegrableOn (fun θ => Real.log ‖gstar θ - y‖) (Ioc 0 (2 * π)) ∧
        (2 * π)⁻¹ * (∫ θ in Ioc 0 (2 * π), Real.log ‖gstar θ - y‖) = Real.log ‖g 0 - y‖

end YeChenII.HiRadialMeanSpec
