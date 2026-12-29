import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridMeasurable

noncomputable section
open MeasureTheory A056.GridSweep
open scoped ENNReal
namespace A056.GridExpectations.Spec

def slope : Prop :=
  ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η → ∀ t : ℝ,
    (∀ᵐ v ∂volume.restrict (Set.Ioo 0 δ), DifferentiableAt ℝ (gridCoordinate δ η v) t) ∧
    (∫⁻ v in Set.Ioo 0 δ, ENNReal.ofReal |deriv (gridCoordinate δ η v) t|) = ENNReal.ofReal δ

/-- In particular take the input measure to be Hausdorff measure on any piece. -/
def avoid : Prop :=
  ∀ {N : ℕ} {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∀ (μ : Measure (E N)) [IsFiniteMeasure μ], ∀ᵐ v ∂gridLaw N δ,
      ∀ᵐ x ∂μ, ∀ i : Fin N, ∀ j : ℤ,
        x i ≠ v i + j * δ - η * δ ∧ x i ≠ v i + j * δ + η * δ

/-- Product for any diagonal minor, with uncompressed factors equal to one. -/
def minors : Prop :=
  ∀ {N : ℕ} {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∀ (x : E N) (s : Finset (Fin N)),
    (∫⁻ v, ∏ i ∈ s, ENNReal.ofReal |deriv (gridCoordinate δ η (v i)) (x i)|
      ∂gridLaw N δ) = 1

def bounds : Prop :=
  ∀ N : ℕ, ∃ c : ℝ≥0∞, c < ∞ ∧
    ∀ {δ η : ℝ}, 0 < δ → gridWidthOK η →
    ∀ (P : ↥(gridShifts N δ) → Pushes N) (S : ↥(gridShifts N δ) → Fin N → Step N),
      (∀ v, IsSweep δ η v.val (P v) (S v)) →
      ∀ (m : ℤ) (A : PolyhedralChain N m),
        let ν := (gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N)
        (∀ r ≤ N, (∫⁻ v, polyhedralMass (P v r m A) ∂ν) ≤ c * polyhedralMass A) ∧
        (∫⁻ v, polyhedralMass (total (P v) (S v) m A) ∂ν) ≤
          c * ENNReal.ofReal δ * polyhedralMass A ∧
        (∀ r ≤ N, (∫⁻ v, polyhedralFlat (P v r m A) ∂ν) ≤ c * polyhedralFlat A) ∧
        (∫⁻ v, polyhedralFlat (total (P v) (S v) m A) ∂ν) ≤
          c * (1 + ENNReal.ofReal δ) * polyhedralFlat A

end A056.GridExpectations.Spec
