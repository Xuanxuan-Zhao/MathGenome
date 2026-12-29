import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridExpectations
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridSkeleton
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.CubicalRigidity

noncomputable section
open MeasureTheory A056.GridSweep
open scoped ENNReal
namespace A056.GridStabilization

/-- Equality as currents throughout an entire punctured interval. -/
def Stable {N : ℕ} {m : ℤ} (δ : ℝ) (v : E N) (A B : PolyhedralChain N m) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, gridWidthOK η → η < ε →
    IsPushLimit A.val (gridCompression δ η v) B.val

namespace Spec

/-- Measurability even for the discrete sigma algebra on the countable cubical range. -/
def stabilization : Prop :=
  ∀ N : ℕ, ∃ c : ℝ≥0∞, c < ∞ ∧ ∀ {δ : ℝ}, 0 < δ → ∀ m : ℤ,
    ∃ P : PolyhedralChain N m → ↥(gridShifts N δ) → PolyhedralChain N m,
      let ν := (gridLaw N δ).comap (Subtype.val : ↥(gridShifts N δ) → E N)
      (∀ A, (∀ s : Set (PolyhedralChain N m), MeasurableSet (P A ⁻¹' s)) ∧
        (∀ v, IsCubical δ (P A v) ∧ currentSupport (P A v).val ⊆
          nearby (2*N*δ) (currentSupport A.val)) ∧
        (∀ᵐ v ∂ν, Stable δ v.val A (P A v)) ∧
        (∫⁻ v, polyhedralMass (P A v) ∂ν) ≤ c * polyhedralMass A ∧
        (∫⁻ v, polyhedralFlat (P A v) ∂ν) ≤ c * polyhedralFlat A) ∧
      ∀ A B (v : ↥(gridShifts N δ)), Stable δ v.val A (P A v) → Stable δ v.val B (P B v) →
        Stable δ v.val (A+B) (P (A+B) v) → P (A+B) v = P A v + P B v

end Spec
end A056.GridStabilization
