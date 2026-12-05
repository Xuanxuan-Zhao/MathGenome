import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Poisson summation on a cubical lattice (AN06-C01-03). -/

namespace Specs.AN06.Fourier.PoissonSummation

noncomputable section

/-- Coordinate inclusion of the integer lattice in Euclidean space. -/
def latticePoint {d : ℕ} (k : Fin d → ℤ) : Euclidean d :=
  WithLp.toLp 2 (fun j => (k j : ℝ))

def spatialTerm {d : ℕ} (T : ℝ) (f : Schwartz d) (k : Fin d → ℤ)
    (x : Euclidean d) : ℂ :=
  f (x + T • latticePoint k)

def fourierTerm {d : ℕ} (T : ℝ) (f : Schwartz d) (m : Fin d → ℤ)
    (x : Euclidean d) : ℂ :=
  integralFourier (f : Euclidean d → ℂ) (T⁻¹ • latticePoint m) *
    Complex.exp (((2 * Real.pi * dot (latticePoint m) x / T : ℝ) : ℂ) * Complex.I)

/-- The limits are taken along finite subsets of the integer lattice, ordered by inclusion. -/
def poissonSummationType : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (f : Schwartz d) (T : ℝ), 0 < T →
    (∀ x : Euclidean d, Summable (fun k : Fin d → ℤ => ‖spatialTerm T f k x‖)) ∧
    (∀ x : Euclidean d, Summable (fun m : Fin d → ℤ => ‖fourierTerm T f m x‖)) ∧
    TendstoLocallyUniformly
      (fun s : Finset (Fin d → ℤ) => fun x => ∑ k ∈ s, spatialTerm T f k x)
      (fun x => ∑' k : Fin d → ℤ, spatialTerm T f k x) Filter.atTop ∧
    TendstoLocallyUniformly
      (fun s : Finset (Fin d → ℤ) => fun x => ∑ m ∈ s, fourierTerm T f m x)
      (fun x => ∑' m : Fin d → ℤ, fourierTerm T f m x) Filter.atTop ∧
    TendstoUniformly
      (fun s : Finset (Fin d → ℤ) => fun x => ∑ m ∈ s, fourierTerm T f m x)
      (fun x => ∑' m : Fin d → ℤ, fourierTerm T f m x) Filter.atTop ∧
    (∀ x : Euclidean d,
      (∑' k : Fin d → ℤ, spatialTerm T f k x) =
        ((T ^ d)⁻¹ : ℝ) • (∑' m : Fin d → ℤ, fourierTerm T f m x))

end

end Specs.AN06.Fourier.PoissonSummation
