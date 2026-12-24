import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnPower
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Potential

open Set MeasureTheory
open D12Complex.Chordal (chordal)
open YeChenII.DiskSpec YeChenII.CoverdefsSpec YeChenII.GreenSpec

namespace YeChenII.GreenBoundsSpec

/-- Uniform logarithmic moment of a complement measure taken at the
nearest boundary point and at the truncated boundary-distance scale. -/
def uniformlyThick_nearestLogMoment_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ r₀ α K M : ℝ, 0 < r₀ ∧ 0 < α ∧ α < 1 ∧ 0 < K ∧ 0 < M ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U,
        let r := boundaryDistance U x
        let s := min r (r₀ / 2)
        ∃ a ∈ Uᶜ, sphericalDist x a = r ∧
          ∃ μ : Measure S, IsProbabilityMeasure μ ∧
            μ ((Uᶜ ∩ closure (sphericalDisk a s))ᶜ) = 0 ∧
            (∀ (z : S) (t : ℝ), 0 < t →
              μ (sphericalDisk z t) ≤ ENNReal.ofReal (K * (t / s) ^ α)) ∧
            ∀ z : S, Integrable (fun w => max (Real.log (r / chordal z w)) 0) μ ∧
              (∫ w, max (Real.log (r / chordal z w)) 0 ∂μ) ≤ M

/-- A finite complement charge yields a harmonic chordal log ratio off
its support and the pole, with the normalized logarithmic part at the pole. -/
def chordalLogRatio_harmonic_type : Prop :=
  ∀ {U : Set S} {μ : Measure S} {x : S}, IsOpen U → x ∈ U →
    IsProbabilityMeasure μ → μ U = 0 →
    ∀ C : ℝ,
      let B : S → ℝ := fun z => C + ∫ w, Real.log (chordal z w / chordal z x) ∂μ
      SphereHarmonicOn (U \ {x}) B ∧ HasSphereLogPole U x B

/-- Existence and uniform local and far estimates for the canonical Green
kernel, using its zero extension off the component of the pole. -/
def uniformlyThick_greenBounds_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ C₀ a c C : ℝ, 0 < C₀ ∧ 0 < a ∧ 0 < c ∧ 0 < C ∧
      (∀ U ∈ 𝒰, ∀ x ∈ U,
        let r := boundaryDistance U x
        HasSphereGreen U x ∧
          (∀ z : S, z ≠ x →
            sphereGreen U x z ≤ C₀ + Real.log (1 + 2 * r / chordal z x)) ∧
          (∀ z : S, 0 < sphericalDist x z → sphericalDist x z < r →
            Real.log (Real.tan r / Real.tan (sphericalDist x z)) ≤ sphereGreen U x z) ∧
          (∀ z : S, 0 < sphericalDist x z → sphericalDist x z < a * r →
            Real.log (c * r / sphericalDist x z) ≤ sphereGreen U x z ∧
            sphereGreen U x z ≤ Real.log (C * r / sphericalDist x z))) ∧
      ∀ τ : ℝ, 0 < τ → ∃ Cτ : ℝ, 0 < Cτ ∧
        ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ z : S,
          τ * boundaryDistance U x ≤ sphericalDist x z → sphereGreen U x z ≤ Cτ

end YeChenII.GreenBoundsSpec
