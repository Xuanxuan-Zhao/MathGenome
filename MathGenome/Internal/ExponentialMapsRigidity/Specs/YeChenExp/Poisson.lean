import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Harmonic
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch13.DiskDirichlet
import Mathlib.Order.Filter.Ultrafilter.Basic

open D12Complex Filter Metric Set
open scoped Topology

namespace Specs.YeChenExp.Poisson

def harmonic_poisson_representation_type : Prop :=
  ∀ (U : Set ℂ) (u : ℂ → ℝ) (a : ℂ) (R : ℝ),
    HarmonicOn U u → 0 < R → closedBall a R ⊆ U →
    ∀ z ∈ ball a R,
      u z = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ((R ^ 2 - ‖z - a‖ ^ 2) / ‖circleMap a R t - z‖ ^ 2) *
          u (circleMap a R t)

def harmonic_gradient_bound_type : Prop :=
  ∀ (u : ℂ → ℝ) (a : ℂ) (R M : ℝ), 0 < R → 0 ≤ M →
    HarmonicOn (ball a R) u → (∀ z ∈ ball a R, ‖u z‖ ≤ M) →
    ∀ z ∈ ball a R, ‖fderiv ℝ u z‖ ≤ 8 * M / (R - ‖z - a‖)

def harnack_disk_type : Prop :=
  ∀ (u : ℂ → ℝ) (a : ℂ) (R : ℝ), 0 < R →
    HarmonicOn (ball a R) u → (∀ w ∈ ball a R, 0 ≤ u w) →
    ∀ z ∈ ball a R,
      (R - ‖z - a‖) / (R + ‖z - a‖) * u a ≤ u z ∧
      u z ≤ (R + ‖z - a‖) / (R - ‖z - a‖) * u a

def harnack_compact_type : Prop :=
  ∀ (U : Set ℂ), IsDomain U → ∀ a ∈ U,
    ∀ (K : Set ℂ), IsCompact K → K ⊆ U →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℂ → ℝ),
        HarmonicOn U u → (∀ w ∈ U, 0 ≤ u w) →
        ∀ z ∈ K, C⁻¹ * u a ≤ u z ∧ u z ≤ C * u a

/-- Every compact subset of the limiting domain is eventually in the domains
of the functions. The bound at the marked point allows normalizations by a
common upper bound, including the normalization used for the slice family. -/
def harmonic_ultrafilter_compactness_type.{v} : Prop :=
  ∀ {ι : Type v} (l : Ultrafilter ι) (U : Set ℂ) (Uᵢ : ι → Set ℂ)
    (u : ι → ℂ → ℝ) (a : ℂ) (M : ℝ),
    IsDomain U → a ∈ U →
    (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ i in (l : Filter ι), K ⊆ Uᵢ i) →
    (∀ i, HarmonicOn (Uᵢ i) (u i) ∧ ∀ z ∈ Uᵢ i, 0 ≤ u i z) →
    (∀ᶠ i in (l : Filter ι), u i a ≤ M) →
    ∃ v : ℂ → ℝ, HarmonicOn U v ∧ (∀ z ∈ U, 0 ≤ v z) ∧
      TendstoLocallyUniformlyOn u v (l : Filter ι) U ∧
      TendstoLocallyUniformlyOn (fun i => fderiv ℝ (u i)) (fderiv ℝ v) (l : Filter ι) U

def harmonic_subsequence_compactness_type : Prop :=
  ∀ (U : Set ℂ) (Uₙ : ℕ → Set ℂ) (u : ℕ → ℂ → ℝ) (a : ℂ) (M : ℝ),
    IsDomain U → a ∈ U →
    (∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ n in atTop, K ⊆ Uₙ n) →
    (∀ n, HarmonicOn (Uₙ n) (u n) ∧ ∀ z ∈ Uₙ n, 0 ≤ u n z) →
    (∀ᶠ n in atTop, u n a ≤ M) →
    ∃ (φ : ℕ → ℕ) (v : ℂ → ℝ), StrictMono φ ∧ HarmonicOn U v ∧
      (∀ z ∈ U, 0 ≤ v z) ∧
      TendstoLocallyUniformlyOn (fun n => u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U

end Specs.YeChenExp.Poisson
