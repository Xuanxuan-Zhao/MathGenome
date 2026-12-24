import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

open Filter
open scoped ENNReal NNReal ContDiff

namespace Specs.YeChenExp.NormalizedCompactness

open Base WeakData

abbrev FixesSphereMarks_type := (Sphere → Sphere) → Prop

/-- The deformation normalization at zero, the period, and infinity. -/
def FixesSphereMarks : FixesSphereMarks_type := fun H =>
  H (D12Complex.sphereFinite 0) = D12Complex.sphereFinite 0 ∧
  H (D12Complex.sphereFinite normalizationMark) =
    D12Complex.sphereFinite normalizationMark ∧
  H D12Complex.sphereInfty = D12Complex.sphereInfty

abbrev SmoothSphereMap_type := (Sphere → Sphere) → Prop

/-- Smoothness in every valid source and target coordinate pair. -/
def SmoothSphereMap : SmoothSphereMap_type := fun H =>
  ∀ c d : SphereChart, ContDiffOn ℝ ∞ (chartMap H c d) (chartMapDomain H c d)

abbrev HasSphericalLogModulus_type := ℝ → ℝ → (Sphere → Sphere) → Prop

/-- The diameter estimate on each spherical disk of intrinsic radius
`arctan r`. Its radius in the half-chord metric is `r / sqrt (1 + r²)`. -/
def HasSphericalLogModulus : HasSphericalLogModulus_type := fun R M H =>
  ∀ (p x y : Sphere) (r : ℝ), 0 < r → r < R →
    chordal p x < r / Real.sqrt (1 + r ^ 2) →
    chordal p y < r / Real.sqrt (1 + r ^ 2) →
    chordal (H x) (H y) ≤ M / Real.sqrt (Real.log (R / r))

abbrev TendstoUniformlyChordal_type :=
  (ℕ → Sphere → Sphere) → (Sphere → Sphere) → Prop

/-- Ordinary uniform convergence for the shared chordal metric. -/
def TendstoUniformlyChordal : TendstoUniformlyChordal_type := fun F H =>
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, chordal (F n x) (H x) < ε

def normalized_spherical_modulus_type : Prop :=
  ∀ C : ℝ≥0, ∃ R M : ℝ, 0 < R ∧ 0 < M ∧
    ∀ H : Sphere ≃ₜ Sphere, FixesSphereMarks H → SmoothSphereMap H →
      smoothSphericalDirichletEnergy H ≤ (C : ℝ≥0∞) →
      HasSphericalLogModulus R M H

def normalized_spherical_compactness_type : Prop :=
  ∀ C : ℝ≥0, ∃ R M : ℝ, 0 < R ∧ 0 < M ∧
    ∀ H : ℕ → (Sphere ≃ₜ Sphere),
      (∀ n, FixesSphereMarks (H n)) →
      (∀ n, SmoothSphereMap (H n) ∧ SmoothSphereMap (H n).symm) →
      (∀ n, smoothSphericalDirichletEnergy (H n) ≤ (C : ℝ≥0∞) ∧
        smoothSphericalDirichletEnergy (H n).symm ≤ (C : ℝ≥0∞)) →
      (∀ n, HasSphericalLogModulus R M (H n) ∧
        HasSphericalLogModulus R M (H n).symm) ∧
      ∃ (k : ℕ → ℕ) (G : Sphere ≃ₜ Sphere), StrictMono k ∧ FixesSphereMarks G ∧
        TendstoUniformlyChordal (fun n x => H (k n) x) G ∧
        TendstoUniformlyChordal (fun n x => (H (k n)).symm x) G.symm ∧
        HasSphericalLogModulus R M G ∧ HasSphericalLogModulus R M G.symm

end Specs.YeChenExp.NormalizedCompactness
