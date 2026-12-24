import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSectors
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiReflection
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrRadialEst

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace YeChenII.FiberSpec

open DiskSpec HiRescaledSpec HiActionSpec LimitSpec RatdefsSpec
open HiRadialWeightSpec TrRadialEstSpec
open HiReflectionSpec (angularNull nontangentialLimit)

/-- The open outer arc of the sector. -/
def outerArc (ξ : ℂ) (δ : ℝ) : Set ℂ :=
  unitCircle ∩ Metric.ball ξ δ

/-- Simultaneous finite boundary limits in the original disk coordinate. -/
def fiberBoundaryLimits (C : Set ℂ) (F ψ : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ x ∈ frontier C, ∃ y : ℂ,
    nontangentialLimit ψ unitDisk a x ∧
    nontangentialLimit (F ∘ ψ) unitDisk a y

/-- The local boundary and radius conclusions for each univalent sector. -/
def fiberSectorBoundary_type : Prop :=
  ∀ (C : Set ℂ) (F ψ φ : ℂ → ℂ),
    D12Complex.BiholomorphicPair unitDisk C ψ φ →
    ∀ (ξ : ℂ) (r δ : ℝ), ξ ∈ unitCircle → 0 < r → r < 1 → 0 < δ → δ < 1 →
    let S₀ := HiSectorsSpec.annularSector ξ r δ
    let E := outerArc ξ δ
    UnivalentOn S₀ (F ∘ ψ) →
    ∀ (v g : ℂ → ℂ), D12Complex.BiholomorphicPair unitDisk S₀ v g →
    let u := ψ ∘ v
    let G := F ∘ u
    (∀ z ∈ unitDisk,
      CoverdefsSpec.planeCoveringRadius C (u z) * ‖deriv F (u z)‖ =
        ((1 - ‖v z‖ ^ 2) / ‖deriv v z‖) * ‖deriv G z‖) ∧
    ∃ b : ℂ → ℂ, MapsTo b E unitCircle ∧ InjOn b E ∧
      (∀ a ∈ E, Tendsto v (𝓝[unitDisk] (b a)) (𝓝 a)) ∧
      (∀ A ⊆ E, angularNull (b '' A) ↔ angularNull A) ∧
      angularNull {a ∈ E | ¬ fiberBoundaryLimits C F ψ a} ∧
      ∀ᵐ θ : ℝ ∂volume, radialPoint 1 θ ∈ b '' E →
        ∃ a ∈ E, b a = radialPoint 1 θ ∧
        ∃ x ∈ frontier C, ∃ y : ℂ,
          nontangentialLimit ψ unitDisk a x ∧
          nontangentialLimit (F ∘ ψ) unitDisk a y ∧
          nontangentialLimit u unitDisk (radialPoint 1 θ) x ∧
          Tendsto (fun t : ℝ => u (radialPoint t θ)) (𝓝[<] 1) (𝓝 x) ∧
          nontangentialLimit G unitDisk (radialPoint 1 θ) y ∧
          (∃ K : ℝ, 0 < K ∧ ∀ᶠ t : ℝ in 𝓝[<] 1,
            ((1 - ‖v (radialPoint t θ)‖ ^ 2) / ‖deriv v (radialPoint t θ)‖ ≤ K * (1 - t)) ∧
            CoverdefsSpec.planeCoveringRadius C (u (radialPoint t θ)) *
                ‖deriv F (u (radialPoint t θ))‖ ≤
              K * (1 - t) * ‖deriv G (radialPoint t θ)‖) ∧
          Tendsto (fun m : ℕ => dyadicDerivative G m θ) atTop (𝓝 0) ∧
          Tendsto (fun m : ℕ => CoverdefsSpec.planeCoveringRadius C (u (dyadicPoint m θ)) *
            ‖deriv F (u (dyadicPoint m θ))‖) atTop (𝓝 0)

/-- The sector limits give joint finite boundary values almost everywhere
in the disk coordinate of the fiber domain. -/
def rescaledFiberBoundary_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := rescaledFiberDomain_value h α
    ∀ (ψ φ : ℂ → ℂ), D12Complex.BiholomorphicPair unitDisk C ψ φ →
      ∀ᵐ θ : ℝ ∂volume, fiberBoundaryLimits C h.F ψ (radialPoint 1 θ)

end YeChenII.FiberSpec
