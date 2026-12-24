import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialMean

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace YeChenII.TrRadialEstSpec

open DiskSpec HiRadialWeightSpec

/-- The Stolz region at the unit-circle point with angle `θ`. -/
def approachRegion (θ K : ℝ) : Set ℂ :=
  {z ∈ unitDisk | ‖z - radialPoint 1 θ‖ ≤ K * (1 - ‖z‖)}

def dyadicRadius (m : ℕ) : ℝ := 1 - ((2 : ℝ) ^ m)⁻¹

def dyadicPoint (m : ℕ) (θ : ℝ) : ℂ := radialPoint (dyadicRadius m) θ

def dyadicDerivative (g : ℂ → ℂ) (m : ℕ) (θ : ℝ) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ‖deriv g (dyadicPoint m θ)‖

/-- Lemma 14.8. The tail displacement is expressed as a pointwise bound over
the entire radial tail, which is equivalent to the stated supremum bound. -/
def radialEstimates_type : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ g : ℂ → ℂ, UnivalentOn unitDisk g →
      ∃ gstar : ℝ → ℂ,
        (∀ᵐ θ : ℝ ∂volume, gstar θ ∈ frontier (g '' unitDisk) ∧
          ∀ K : ℝ, 1 < K →
            Tendsto g (𝓝[approachRegion θ K] (radialPoint 1 θ)) (𝓝 (gstar θ))) ∧
        (∀ y : ℂ, y ∉ g '' unitDisk →
          (∀ᵐ θ : ℝ ∂volume, gstar θ ≠ y) ∧
          IntegrableOn (fun θ => Real.log ‖gstar θ - y‖) (Ioc 0 (2 * π)) ∧
          (2 * π)⁻¹ * (∫ θ in Ioc 0 (2 * π), Real.log ‖gstar θ - y‖) =
            Real.log ‖g 0 - y‖) ∧
        ∀ᵐ θ : ℝ ∂volume,
          (∃ B : ℝ, 0 < B ∧ ∀ᶠ m : ℕ in atTop,
            dyadicDerivative g m θ ≤ B * (1 / 2 : ℝ) ^ ((m : ℝ) / 4)) ∧
          ∀ N : ℕ, ∃ m ≥ N,
            (∀ t ∈ Ico (dyadicRadius m) 1,
              ‖g (radialPoint t θ) - g (dyadicPoint m θ)‖ ≤ C * dyadicDerivative g m θ) ∧
            disk (g (dyadicPoint m θ)) (c * dyadicDerivative g m θ) ⊆
              g '' disk (dyadicPoint m θ) (((2 : ℝ) ^ m)⁻¹ / 4)

end YeChenII.TrRadialEstSpec
