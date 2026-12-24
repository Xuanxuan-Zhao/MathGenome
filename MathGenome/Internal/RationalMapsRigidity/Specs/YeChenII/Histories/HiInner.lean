import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiReflection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialWeight
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

open Set MeasureTheory

namespace YeChenII.HiInnerSpec

open DiskSpec HiReflectionSpec HiRadialWeightSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- In positive-scale data, the normalized terminal limit on the component
through zero is an inner function in every conformal disk coordinate. -/
def rescaledFiberInner_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ), IsPositiveRescaledHistory h → ‖h.F 0‖ < α → α < h.α₀ →
    ∀ (ψ φ : ℂ → ℂ), D12Complex.BiholomorphicPair unitDisk (h.positiveComponent α) ψ φ →
      let G := fun z => h.F (ψ z) / (α : ℂ)
      HolomorphicOn unitDisk G ∧ MapsTo G unitDisk unitDisk ∧
        ∀ᵐ θ : ℝ ∂volume, ∃ w ∈ unitCircle,
          nontangentialLimit G unitDisk (radialPoint 1 θ) w

end YeChenII.HiInnerSpec
