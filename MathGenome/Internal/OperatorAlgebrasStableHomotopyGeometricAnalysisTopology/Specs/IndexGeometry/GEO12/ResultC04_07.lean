import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskLimit

open MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Plateau

def parametricPlateau : Prop :=
  ∀ {m : ℕ} (Γ : JordanCurve m), ∃ U : Disk m,
    admissible Γ U ∧ harmonicInterior U.u ∧ weaklyConformal U ∧
    (∀ V, comparisonDisk Γ V → parametricArea U ≤ parametricArea V) ∧
    ∀ v : ℂ → Target m, admissibleTrace Γ (fun z : Circle => v z) →
      ContDiffOn ℝ ∞ v closedDisk →
      (∀ z ∈ closedDisk, Function.Injective (fderivWithin ℝ v closedDisk z)) →
      parametricArea U ≤ ∫⁻ z in interiorDisk, ENNReal.ofReal (Real.sqrt
        (‖fderiv ℝ v z 1‖^2 * ‖fderiv ℝ v z Complex.I‖^2 -
          ⟪fderiv ℝ v z 1,fderiv ℝ v z Complex.I⟫^2))

end Specs.IndexGeometry.GEO12
