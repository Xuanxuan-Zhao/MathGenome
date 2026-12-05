import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C03.Symmetry
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Matrix.Spectrum

open Filter MeasureTheory Set
open scoped Asymptotics BigOperators ContDiff

namespace FourierAN06.Oscillatory

open Specs.AN06.Fourier (Euclidean)
open Specs.D04.C03.Symmetry.Model (hessian)

/-- Critical points in the closed support of the zero-extended amplitude. -/
def stationarySet {d : ℕ} (φ : Euclidean d → ℝ) (a : Euclidean d → ℂ) :
    Set (Euclidean d) :=
  {x ∈ tsupport a | fderiv ℝ φ x = 0}

/-- The number of positive eigenvalues of the symmetric Hessian minus the number
of negative eigenvalues, counted with multiplicity. -/
noncomputable def stationarySignature {d : ℕ} (φ : Euclidean d → ℝ) (x : Euclidean d) : ℝ := by
  classical
  exact if h : (hessian φ x).IsHermitian then
    ({i | 0 < h.eigenvalues i}.ncard : ℝ) - ({i | h.eigenvalues i < 0}.ncard : ℝ)
  else 0

/-- The coefficient contributed by a single nondegenerate stationary point. -/
noncomputable def stationaryContribution {d : ℕ} (φ : Euclidean d → ℝ)
    (a : Euclidean d → ℂ) (x : Euclidean d) (L : ℝ) : ℂ :=
  a x * Complex.exp ((↑(L * φ x + Real.pi * stationarySignature φ x / 4) : ℂ) * Complex.I) /
    (↑(Real.sqrt |(hessian φ x).det|) : ℂ)

end FourierAN06.Oscillatory

namespace Specs.FourierAN06.Oscillatory

open _root_.FourierAN06.Oscillatory
open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Oscillation (SmoothCompactAmplitude oscillatoryIntegral)
open Specs.D04.C03.Symmetry.Model (hessian)

/-- Multidimensional stationary phase and rapid decay in the absence of critical points. -/
def stationaryPhaseType : Prop :=
  ∀ (d : ℕ) (U : Set (Euclidean d)) (a : Euclidean d → ℂ) (φ : Euclidean d → ℝ),
    IsOpen U → SmoothCompactAmplitude U a → ContDiffOn ℝ ∞ φ U →
    (∀ x ∈ stationarySet φ a, (hessian φ x).det ≠ 0) →
    ∃ hS : (stationarySet φ a).Finite,
      (fun L : ℝ => oscillatoryIntegral U φ a L 0 -
        (↑((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
          ∑ x ∈ hS.toFinset, stationaryContribution φ a x L)
        =O[atTop] (fun L : ℝ => L ^ (-(d : ℝ) / 2 - 1)) ∧
      (stationarySet φ a = ∅ → ∀ N : ℕ, 1 ≤ N →
        (fun L : ℝ => oscillatoryIntegral U φ a L 0) =O[atTop] (fun L : ℝ => L ^ (-(N : ℝ))))

end Specs.FourierAN06.Oscillatory
