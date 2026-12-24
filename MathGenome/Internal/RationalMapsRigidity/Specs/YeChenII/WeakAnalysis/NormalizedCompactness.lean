import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcdefs

open Set Filter
open scoped ENNReal Topology ContDiff
open D12Complex (SphereCoordinate)

namespace YeChenII.NormalizedCompactnessSpec

open DiskSpec QcSpec

/-- Smoothness in the finite and reciprocal charts on their actual overlap domains. -/
def SmoothSphereMap (H : S → S) : Prop :=
  ∀ c d : SphereCoordinate,
    ContDiffOn ℝ ∞ (sphereMapIn H c d) (sphereMapCoordinateDomain univ H c d)

/-- Oscillation on every disk of radius `r` in a rotation chart, whose spherical
radius is `arctan r`. -/
def HasLogarithmicOscillation (R M : ℝ) (H : S → S) : Prop :=
  ∀ r : ℝ, 0 < r → r < R → ∀ x y z : S,
    y ∈ sphericalDisk x (Real.arctan r) → z ∈ sphericalDisk x (Real.arctan r) →
    sphericalDist (H y) (H z) ≤ M / Real.sqrt (Real.log (R / r))

/-- Uniform convergence measured with the paper's spherical distance. -/
def SphericalUniformLimit (F : ℕ → S → S) (H : S → S) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : S, sphericalDist (F n x) (H x) < ε

/-- Uniform oscillation for all normalized smooth diffeomorphisms of bounded energy,
with common constants for the maps and their inverses. -/
def normalizedEnergyOscillation_type : Prop :=
  ∀ (p q : Fin 3 → S), Function.Injective p → Function.Injective q →
    ∀ C : ℝ, 0 ≤ C →
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ H : S ≃ₜ S, NormalizedOnTriples p q H →
        SmoothSphereMap H → SmoothSphereMap H.symm →
        sphericalDirichletEnergy H ≤ ENNReal.ofReal C →
        sphericalDirichletEnergy H.symm ≤ ENNReal.ofReal C →
        HasLogarithmicOscillation R M H ∧ HasLogarithmicOscillation R M H.symm

/-- The common disk estimate yields uniform equicontinuity and simultaneous
subsequential uniform convergence to a homeomorphism and its inverse.
Every simultaneous uniform limit has these properties and the same disk estimates. -/
def compactnessFromLogarithmicOscillation_type : Prop :=
  ∀ (p q : Fin 3 → S) (F : ℕ → S ≃ₜ S) (R M : ℝ),
    0 < R → 0 ≤ M →
    (∀ n, NormalizedOnTriples p q (F n)) →
    (∀ n, HasLogarithmicOscillation R M (F n) ∧
      HasLogarithmicOscillation R M (F n).symm) →
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n x y, sphericalDist x y < δ →
      sphericalDist (F n x) (F n y) < ε ∧
      sphericalDist ((F n).symm x) ((F n).symm y) < ε) ∧
    (∀ (σ : ℕ → ℕ) (H G : S → S), StrictMono σ →
      SphericalUniformLimit (fun n => F (σ n)) H →
      SphericalUniformLimit (fun n => (F (σ n)).symm) G →
      ∃ e : S ≃ₜ S, (⇑e = H) ∧ (⇑e.symm = G) ∧
        NormalizedOnTriples p q e ∧
        HasLogarithmicOscillation R M e ∧ HasLogarithmicOscillation R M e.symm) ∧
    (∃ (σ : ℕ → ℕ) (H : S ≃ₜ S), StrictMono σ ∧ NormalizedOnTriples p q H ∧
      SphericalUniformLimit (fun n => F (σ n)) H ∧
      SphericalUniformLimit (fun n => (F (σ n)).symm) H.symm ∧
      HasLogarithmicOscillation R M H ∧ HasLogarithmicOscillation R M H.symm)

end YeChenII.NormalizedCompactnessSpec
