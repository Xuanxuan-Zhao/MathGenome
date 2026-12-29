import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FlatRandomExtension
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridStabilization
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal
namespace A056.Flat
open GridSweep RandomGrid
attribute [local instance] group uniform topology compatible

/-- Uniform estimates for the positive-width operators and their common grid limit.
The box representative is defined everywhere, with the law concentrated on gridShifts. -/
def Spec.grid : Prop :=
  ∃ (_ : Fact IntegerFlatMetric.Spec.laws) (_ : Fact PolyhedralOperations.Spec.boundary),
  ∀ N : ℕ, ∃ c d : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ 0 < d ∧ d < ∞ ∧
  ∀ {δ : ℝ}, 0 < δ →
  let μ := gridLaw N δ
  IsProbabilityMeasure μ ∧
  ∃ (F : ℝ → Family N (fun m => m)) (H : ℝ → Family N (· + 1))
    (G : Family N (fun m => m)),
    (∀ η, gridWidthOK η →
      ∃ (P : E N → Pushes N) (S : E N → Fin N → Step N),
        (∀ v ∈ gridShifts N δ, IsSweep δ η v (P v) (S v)) ∧
        (∀ v ∈ gridShifts N δ, ∃ L T, ExtendsPush (gridCompression δ η v) L (P v N) T) ∧
        ∀ m : ℤ, SeparableSpace (Chain N m) ∧
          Extension δ c c (fun v => P v N m) (F η m) ∧
          Extension δ (c * (1 + ENNReal.ofReal δ)) (c * ENNReal.ofReal δ)
            (fun v => total (P v) (S v) m) (H η m) ∧
          ∀ A : Chain N m,
            (∀ᵐ v ∂μ, ∀ L T, ExtendsPush (gridCompression δ η v) L (P v N) T →
              F η m A v = T m A) ∧
            (∀ᵐ v ∂μ, Identity (F η) (H η) A v) ∧
            (∫⁻ v, norm (F η m A v - A) ∂μ) ≤ c * ENNReal.ofReal δ * normalMass A) ∧
    ∀ m : ℤ,
      (∀ A, @Measurable _ _ _ (borel (Chain N m)) (G m A)) ∧
      (∀ A B, ∀ᵐ v ∂μ, G m (A+B) v = G m A v + G m B v) ∧
      (∀ A B, (∫⁻ v, edist (G m A v) (G m B v) ∂μ) ≤ d * edist A B) ∧
      (∀ A, (∫⁻ v, mass (G m A v) ∂μ) ≤ d * mass A) ∧
      (∀ A, TendstoInMeasure μ (fun η => F η m A) (𝓝[>] (0 : ℝ)) (G m A)) ∧
      (∀ A, (∫⁻ v, norm (A - G m A v) ∂μ) ≤ c * ENNReal.ofReal δ * normalMass A) ∧
      ∀ K, IsChainBox K → ∀ A ∈ inSet K m,
        ∃ Q : E N → PolyhedralChain N m,
          (∀ s : Set (PolyhedralChain N m), MeasurableSet (Q ⁻¹' s)) ∧
          (∀ v, IsCubical δ (Q v) ∧ currentSupport (Q v).val ⊆ nearby (2*N*δ) K) ∧
          (G m A =ᵐ[μ] fun v => embed (Q v)) ∧
          (∫⁻ v, polyhedralMass (Q v) ∂μ) ≤ d * mass A ∧
          (∫⁻ v, norm (A - embed (Q v)) ∂μ) ≤ c * ENNReal.ofReal δ * normalMass A

end A056.Flat
