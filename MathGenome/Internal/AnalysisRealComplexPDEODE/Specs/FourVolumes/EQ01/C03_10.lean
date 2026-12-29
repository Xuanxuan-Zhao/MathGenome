import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Symbols
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
open Filter Topology
open scoped ContDiff
namespace FourVolumes.EQ01.C03_10
open Spatial.Spec

def plane {n : ℕ} (i j : Fin n) : Space n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj j)

def harmonicPoly {n : ℕ} (i j : Fin n) (p : Space n) (k : ℕ) (x : Space n) : ℝ :=
  ((plane i j (x - p)) ^ k).re

/-- An infinite independent sequence in the kernel, tested on the domain itself.
Global smooth extensions suffice, and any normal field works. -/
def KernelStatement : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ Ω : Domain n, (Ω : Set (Space n)).Nonempty →
    ∃ (i j : Fin n) (p : Space n), i ≠ j ∧ p ∈ Ω ∧
      let u := harmonicPoly i j p
      LinearIndependent ℝ (fun k : ℕ => fun x : Ω => u k x) ∧
      ∀ k, ContDiff ℝ ∞ (u k) ∧ laplacian (u k) = 0 ∧
        (∀ x ∈ Ω, laplacian (laplacian (u k)) x = 0) ∧
        ∀ x ∈ frontier (Ω : Set (Space n)), laplacian (u k) x = 0 ∧
          ∀ ν : Space n, fderiv ℝ (laplacian (u k)) x ν = 0

/-- Frozen Laplacian after tangential Fourier transform, a = ‖ξ‖. -/
def normal (a : ℝ) (v : ℝ → ℂ) (r : ℝ) :=
  deriv (deriv v) r - (a : ℂ)^2 * v r

def mode (a : ℝ) (A B : ℂ) (r : ℝ) :=
  (A + B * r) * (Real.exp (-a*r) : ℂ)

def ComplementingAt (a : ℝ) : Prop :=
  ∀ v : ℝ → ℂ, ContDiff ℝ ∞ v → Tendsto v atTop (𝓝 0) →
    (∀ r > 0, normal a (normal a v) r = 0) →
    normal a v 0 = 0 → -deriv (normal a v) 0 = 0 → ∀ r > 0, v r = 0

def FrozenStatement : Prop :=
  ∀ a : ℝ, 0 < a →
    ¬ ComplementingAt a ∧
    (∀ z : ℂ, (z^2 - (a : ℂ)^2)^2 = (z + a)^2 * (z - a)^2) ∧
    ∀ A B : ℂ, let v := mode a A B
      ContDiff ℝ ∞ v ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ r, normal a v r = -2 * a * B * Real.exp (-a*r)) ∧
      normal a (normal a v) = 0 ∧
      normal a v 0 = -2 * a * B ∧ -deriv (normal a v) 0 = -2 * (a : ℂ)^2 * B ∧
      (v 0 = 0 → deriv v 0 = 0 → A = 0 ∧ B = 0)

def FrequencyStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∃ ξ : Space (n-1), ξ ≠ 0) ∧
    ∀ ξ : Space (n-1), ξ ≠ 0 → ¬ ComplementingAt ‖ξ‖

end FourVolumes.EQ01.C03_10
