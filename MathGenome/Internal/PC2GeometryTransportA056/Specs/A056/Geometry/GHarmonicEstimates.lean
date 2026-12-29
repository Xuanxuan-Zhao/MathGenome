import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open MeasureTheory
namespace A056.Geometry.GHarmonicEstimatesSpec

def eigenvalue (n l : ℕ) : ℝ := (l : ℝ) * (l + n - 2)

def surfaceNorm {n : ℕ} (f : UnitSphere n → ℝ) : ℝ :=
  Real.sqrt (∫ u, f u * f u ∂σ n)

def shifted {n : ℕ} (f : UnitSphere n → ℝ) := f - sphereLaplacian f

def orthogonality : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l k : ℕ}, l ≠ k → ∀ {Y Z : UnitSphere n → ℝ},
    Y ∈ sphericalHarmonics n l → Z ∈ sphericalHarmonics n k →
    (∫ u, Y u * Z u ∂σ n) = 0

def projection : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (l : ℕ) {h : UnitSphere n → ℝ}, SphereSmooth h →
    ∃ Y, IsHarmonicProjection l h Y

def decay : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l : ℕ} {h Y : UnitSphere n → ℝ}, SphereSmooth h →
    IsHarmonicProjection l h Y → ∀ M : ℕ,
      surfaceNorm Y ≤ ((1 + eigenvalue n l)^M)⁻¹ * surfaceNorm (shifted^[M] h)

def uniform : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l : ℕ} {Y : UnitSphere n → ℝ}, Y ∈ sphericalHarmonics n l →
    ∀ (L : List (Fin n × Fin n)) (u : UnitSphere n),
      ‖L.foldr (fun ij g => rotationDerivative ij.1 ij.2 g) Y u‖ ≤
        Real.sqrt ((Module.finrank ℝ (sphericalHarmonics n l) : ℝ) / (n * (κ n).toReal)) *
          Real.sqrt (1 + eigenvalue n l) ^ L.length * surfaceNorm Y

end A056.Geometry.GHarmonicEstimatesSpec
