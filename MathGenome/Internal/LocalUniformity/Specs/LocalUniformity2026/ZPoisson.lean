import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZConventions
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace LocalUniformity.Eisenstein

noncomputable section

/-- The real coordinates of a full lattice are specified by an invertible map
applied to the standard integral lattice with basis (1,i). -/
def planeLattice (A : ℂ ≃ₗ[ℝ] ℂ) : Set ℂ :=
  Set.range (fun n : Fin 2 → ℤ => A ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I))

/-- The annihilator for the Eisenstein trace pairing. -/
def traceDual (L : Set ℂ) : Set ℂ := {w | ∀ v ∈ L, phase (v * w) = 1}

/-- The normalized area of the basis parallelogram. -/
def cellArea (u v : ℂ) : ℝ :=
  (haar (parallelepiped (![u, v] : Fin 2 → ℂ))).toReal

namespace PoissonSpec

def areaStatement : Prop :=
  cellArea 1 omega = 1

def inversionStatement : Prop :=
  ∀ (f : SchwartzMap ℂ ℂ) (x : ℂ),
    Integrable (fun w => fourier f w * phase (x * w)) haar ∧
    f x = ∫ w, fourier f w * phase (x * w) ∂haar

def translatedStatement : Prop :=
  ∀ (A : ℂ ≃ₗ[ℝ] ℂ) (f : SchwartzMap ℂ ℂ) (x : ℂ),
    Summable (fun v : planeLattice A => ‖f (x + v)‖) ∧
    Summable (fun w : traceDual (planeLattice A) => ‖fourier f w * phase (x * w)‖) ∧
    (∑' v : planeLattice A, f (x + v)) =
      (cellArea (A 1) (A Complex.I))⁻¹ •
        (∑' w : traceDual (planeLattice A), fourier f w * phase (x * w))

def scaledDualStatement : Prop :=
  ∀ b : ℂ, b ≠ 0 →
    traceDual ((fun v => b * v) '' lattice) = (fun w => b⁻¹ * w) '' lattice

def scaledAreaStatement : Prop :=
  ∀ b : ℂ, b ≠ 0 → cellArea b (b * omega) = normSquared b

def scaledTranslatedStatement : Prop :=
  ∀ (b : ℂ), b ≠ 0 → ∀ (f : SchwartzMap ℂ ℂ) (x : ℂ),
    Summable (fun n : Integer => ‖f (x + b * embedding n)‖) ∧
    Summable (fun n : Integer =>
      ‖fourier f (b⁻¹ * embedding n) * phase (x * (b⁻¹ * embedding n))‖) ∧
    (∑' n : Integer, f (x + b * embedding n)) =
      (normSquared b)⁻¹ •
        (∑' n : Integer, fourier f (b⁻¹ * embedding n) * phase (x * (b⁻¹ * embedding n)))

/-- Poisson summation in a residue class after dilating the spatial test. -/
def dilatedClassStatement : Prop :=
  ∀ (b : ℂ), b ≠ 0 → ∀ (f : SchwartzMap ℂ ℂ) (x : ℂ) (r : ℝ), 0 < r →
    Summable (fun n : Integer => ‖f (r • (x + b * embedding n))‖) ∧
    Summable (fun n : Integer =>
      ‖fourier f (r⁻¹ • (b⁻¹ * embedding n)) * phase (x * (b⁻¹ * embedding n))‖) ∧
    (∑' n : Integer, f (r • (x + b * embedding n))) =
      (normSquared b * r ^ 2)⁻¹ •
        (∑' n : Integer,
          fourier f (r⁻¹ • (b⁻¹ * embedding n)) * phase (x * (b⁻¹ * embedding n)))

def gaussianStatement : Prop :=
  let g : ℂ → ℂ := fun z => (Real.exp (-(2 * Real.pi / Real.sqrt 3) * normSquared z) : ℂ)
  fourier g = g

end PoissonSpec
end

end LocalUniformity.Eisenstein
