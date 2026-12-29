import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_TOP_DEGREE

open TopologicalSpace MeasureTheory
namespace A056.ProjectionComponentSpec

/-- In oriented orthonormal coordinates on the plane, take p to be the
projection in these coordinates and a the Euclidean volume covector.
The assertion holds for arbitrary linear maps and top covectors. -/
def null : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → ∀ (T : AmbientCurrent N m), CompactNormal T →
    ∀ (ν : CurrentVectorMeasure (⊤ : Opens (E N)) m), CurrentRepresentation T ν →
    ∀ (τ : ↥(⊤ : Opens (E N)) → ExteriorVector N m),
    @Measurable _ _ _ (borel _) τ → (∀ᵐ x ∂ν.variation, massNorm (τ x) = 1) →
    (∀ α : AmbientTest N m, T α = ∫ x, τ x (α x) ∂ν.variation) →
    ∀ (p : E N →L[ℝ] E m) (a : Covector m m) (Z : Set (E m)),
    MeasurableSet Z → volume Z = 0 →
    let g := fun x => τ x (exteriorPullback p m a)
    let A := (fun x : ↥(⊤ : Opens (E N)) => p x.val) ⁻¹' Z
    (∀ᵐ x ∂ν.variation.restrict A, g x = 0) ∧
      (ν.variation.withDensityᵥ g).variation A = 0

end A056.ProjectionComponentSpec
