import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.NormalDefs

noncomputable section

namespace YeChenII.GeomDistortionSpec

open DiskSpec

/-- The omitted pair may depend on the map. -/
def family (U : Set ℂ) (σ : ℝ) : Set (ℂ → S) :=
  {f | PlaneSphereUnivalentOn U f ∧
    ∃ p q : S, p ∉ f '' U ∧ q ∉ f '' U ∧ σ ≤ sphericalDist p q}

def sphericalDistortionNormal_type : Prop :=
  ∀ (a : ℂ) (R σ : ℝ), 0 < R → 0 < σ →
    NormalSpec.NormalOn (disk a R) (family (disk a R) σ)

/-- Uniform derivative estimates on each closed subdisk of the source. -/
def sphericalDistortionDerivatives_type : Prop :=
  ∀ (a b : ℂ) (R ρ σ : ℝ), 0 < R → 0 ≤ ρ → 0 < σ →
    Metric.closedBall b ρ ⊆ disk a R →
    (∃ B M : ℝ, 0 < B ∧ 1 ≤ M ∧
      ∀ f ∈ family (disk a R) σ, ∀ z ∈ Metric.closedBall b ρ,
        0 < planeSphericalDeriv f z ∧ planeSphericalDeriv f z ≤ B ∧
        ∀ w ∈ Metric.closedBall b ρ,
          planeSphericalDeriv f z / planeSphericalDeriv f w ≤ M) ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ f ∈ family (disk a R) σ,
        ∀ z ∈ Metric.closedBall b ρ, ∀ w ∈ Metric.closedBall b ρ, dist z w < δ →
          |planeSphericalDeriv f z / planeSphericalDeriv f w - 1| < ε

def sphericalDistortionDisks_type : Prop :=
  ∀ (a b : ℂ) (R ρ σ : ℝ), 0 < R → 0 ≤ ρ → 0 < σ →
    Metric.closedBall b ρ ⊆ disk a R →
    ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧
      ∀ f ∈ family (disk a R) σ, ∀ z ∈ Metric.closedBall b ρ,
        ∀ r : ℝ, 0 < r → r < r₀ →
          sphericalDisk (f z) (c * r * planeSphericalDeriv f z) ⊆ f '' disk z r ∧
          f '' disk z r ⊆ sphericalDisk (f z) (C * r * planeSphericalDeriv f z)

end YeChenII.GeomDistortionSpec
