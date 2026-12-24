import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.Reflection
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.RiemannMapping
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch15.PlanarEquivalences

open Set
open D12Complex (BiholomorphicPair PiecewiseC1Path)
open D12Complex.Mobius (Coefficients Regular mobiusMap)
open D12Complex.Reflection (chartParam chartProjection)

noncomputable section

namespace YeChenII.PlanarSpec

open DiskSpec

abbrev chartDomain_type := Coefficients → Set S → Set ℂ

/-- The domain in the coordinate in which the chosen omitted point is infinity. -/
def chartDomain : chartDomain_type := fun M U => chartParam M ⁻¹' U

def exists_mobius_pole_type : Prop :=
  ∀ p : S, ∃ M : Coefficients, Regular M ∧ mobiusMap M p = sphereInfty

/-- The seven planar conditions with the topological conditions read on the original sphere. -/
def sphere_planar_equivalences_type : Prop :=
  ∀ (U : Set S) (p : S) (M : Coefficients), IsOpen U → IsConnected U →
    p ∉ U → Regular M → mobiusMap M p = sphereInfty →
    let Ω := chartDomain M U
    IsDomain Ω ∧ List.TFAE [
      IsSimplyConnected U,
      IsConnected Uᶜ,
      (∀ f : ℂ → ℂ, HolomorphicOn Ω f →
        ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed → γ.integral f = 0),
      (∀ f : ℂ → ℂ, HolomorphicOn Ω f →
        ∃ F : ℂ → ℂ, HolomorphicOn Ω F ∧ ∀ z ∈ Ω, deriv F z = f z),
      (∀ f : ℂ → ℂ, HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
        ∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z),
      (∀ f : ℂ → ℂ, HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
        ∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ 2 = f z),
      (∀ f : ℂ → ℂ, HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
        ∀ n : ℕ, 0 < n →
          ∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z)]

def sphere_simply_connected_iff_type : Prop :=
  ∀ U : Set S, IsOpen U → IsConnected U → U ≠ univ →
    (IsSimplyConnected U ↔ IsConnected Uᶜ)

def simply_connected_planar_calculus_type : Prop :=
  ∀ Ω : Set ℂ, IsDomain Ω → IsSimplyConnected Ω →
    (∀ f : ℂ → ℂ, HolomorphicOn Ω f →
      ∃ F : ℂ → ℂ, HolomorphicOn Ω F ∧ ∀ z ∈ Ω, deriv F z = f z) ∧
    (∀ f : ℂ → ℂ, HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
      ∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z) ∧
    (∀ f : ℂ → ℂ, HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
      ∀ n : ℕ, 0 < n →
        ∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z)

def normalized_riemann_pair_type : Prop :=
  ∀ Ω : Set ℂ, IsDomain Ω → IsSimplyConnected Ω → Ω ≠ univ →
    ∀ z₀ ∈ Ω, ∃ F G : ℂ → ℂ,
      BiholomorphicPair Ω unitDisk F G ∧ F z₀ = 0 ∧ G 0 = z₀ ∧
      (∃ t : ℝ, 0 < t ∧ deriv F z₀ = (t : ℂ)) ∧
      ∀ F' G' : ℂ → ℂ, BiholomorphicPair Ω unitDisk F' G' →
        F' z₀ = 0 → (∃ t : ℝ, 0 < t ∧ deriv F' z₀ = (t : ℂ)) →
        EqOn F' F Ω ∧ EqOn G' G unitDisk

/-- A pointed spherical domain with two distinct omissions has a conformal
disk parametrization, with positive derivative for the forward map in
the specified plane chart. -/
def normalized_sphere_riemann_pair_type : Prop :=
  ∀ (U : Set S) (p q : S) (M : Coefficients),
    IsOpen U → IsConnected U → IsSimplyConnected U →
    p ∉ U → q ∉ U → p ≠ q → Regular M → mobiusMap M p = sphereInfty →
    ∀ x ∈ U, ∃ (F : S → ℂ) (G : ℂ → S),
      SpherePlaneHolomorphicOn U F ∧ PlaneSphereHolomorphicOn unitDisk G ∧
      MapsTo F U unitDisk ∧ MapsTo G unitDisk U ∧
      LeftInvOn G F U ∧ RightInvOn G F unitDisk ∧ F x = 0 ∧ G 0 = x ∧
      ∃ t : ℝ, 0 < t ∧ deriv (F ∘ chartParam M) (chartProjection M x) = (t : ℂ)

end YeChenII.PlanarSpec
