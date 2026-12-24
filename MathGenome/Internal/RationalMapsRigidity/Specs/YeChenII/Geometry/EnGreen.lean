import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.GreenBounds

open Set Filter
open YeChenII.DiskSpec YeChenII.CoverdefsSpec YeChenII.GreenSpec
open scoped Topology

namespace YeChenII.EnGreenSpec

/-- Uniform local and far estimates, the power bound away from the diagonal,
and zero boundary limits for the Green kernel with its zero extension.
The extended kernel includes the pole in the superlevel implication. -/
def uniformlyThick_green_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    (∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U,
        HasSphereGreen U x ∧
        ∀ y : S, 0 < sphericalDist x y → sphericalDist x y < a * boundaryDistance U x →
          Real.log (c * boundaryDistance U x / sphericalDist x y) ≤ sphereGreen U x y ∧
          sphereGreen U x y ≤ Real.log (C * boundaryDistance U x / sphericalDist x y)) ∧
    (∀ τ : ℝ, 0 < τ → ∃ Cτ : ℝ, 0 < Cτ ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y : S,
        τ * boundaryDistance U x ≤ sphericalDist x y → sphereGreen U x y ≤ Cτ) ∧
    (∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y : S, x ≠ y →
        let r := min (boundaryDistance U x) (boundaryDistance U y)
        let d := sphericalDist x y
        4 * r ≤ d → sphereGreen U x y ≤ C * (r / d) ^ ν) ∧
    (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ b ∈ frontier U, Tendsto (sphereGreen U x) (𝓝 b) (𝓝 0)) ∧
    ∀ χ : ℝ, 0 < χ → ∃ Cχ : ℝ, 0 < Cχ ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y : S, ENNReal.ofReal χ < sphereGreenExtended U x y →
        sphericalDist x y ≤ Cχ * min (boundaryDistance U x) (boundaryDistance U y)

end YeChenII.EnGreenSpec
