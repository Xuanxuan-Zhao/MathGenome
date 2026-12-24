import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.GreenBounds

open Set Filter MeasureTheory
open D12Complex.Chordal (chordal)
open YeChenII.DiskSpec YeChenII.CoverdefsSpec YeChenII.GreenSpec
open scoped Topology

namespace YeChenII.GreenDecaySpec

/-- Complementary mass gives a harmonic barrier at every sufficiently small scale. -/
def uniformlyThick_greenBarrier_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ t₀ M c₀ : ℝ, 0 < t₀ ∧ 0 < M ∧ 0 < c₀ ∧ c₀ < 1 ∧
      ∀ U ∈ 𝒰, ∀ b ∈ Uᶜ, ∀ t : ℝ, 0 < t → t < t₀ →
        ∃ b' : S, sphericalDist b b' = Real.pi / 2 ∧
        ∃ μ : Measure S, IsProbabilityMeasure μ ∧
          μ ((Uᶜ ∩ closure (sphericalDisk b t))ᶜ) = 0 ∧
          let v : S → ℝ := fun z =>
            M⁻¹ * ∫ w, Real.log (4 * t * chordal z b' / chordal z w) ∂μ
          SphereHarmonicOn (U ∩ sphericalDisk b (12 * t)) v ∧
            (∀ z, v z ≤ 1) ∧
            (∀ z ∈ sphericalDisk b t, c₀ ≤ v z) ∧
            (∀ z, sphericalDist b z = 12 * t → v z ≤ 0)

/-- A disk about a complementary point contracts the Green supremum when the
larger disk stays away from the pole. -/
def uniformlyThick_greenContraction_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ t₀ c₀ : ℝ, 0 < t₀ ∧ 0 < c₀ ∧ c₀ < 1 ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ b ∈ Uᶜ, ∀ t : ℝ,
        0 < t → t < t₀ → 12 * t < sphericalDist b x →
        sSup (sphereGreen U x '' sphericalDisk b t) ≤
          (1 - c₀) * sSup (sphereGreen U x '' sphericalDisk b (12 * t))

/-- The uniform power estimate, zero boundary limits, and the resulting
separation estimate for each positive Green level. -/
def uniformlyThick_greenDecay_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    (∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        let r := min (boundaryDistance U x) (boundaryDistance U y)
        let d := sphericalDist x y
        4 * r ≤ d → sphereGreen U x y ≤ C * (r / d) ^ ν) ∧
    (∀ U ∈ 𝒰, ∀ x ∈ U, ∀ b ∈ frontier U,
      Tendsto (sphereGreen U x) (𝓝 b) (𝓝 0)) ∧
    ∀ χ : ℝ, 0 < χ → ∃ Cχ : ℝ, 0 < Cχ ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, χ < sphereGreen U x y →
        sphericalDist x y ≤ Cχ * min (boundaryDistance U x) (boundaryDistance U y)

end YeChenII.GreenDecaySpec
