import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Metric Filter
open scoped Topology

namespace Specs.FourVolumeAnalysis.AN02

def lipschitzIntegralTruncation : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : P) (R : ℝ) (f : P → S → Y) (D : P → S → P →L[ℝ] Y) (k : S → ℝ),
    0 < R →
    (∀ p ∈ ball c R, AEStronglyMeasurable (f p) μ) →
    (∀ p ∈ ball c R, AEStronglyMeasurable (D p) μ) →
    Integrable (f c) μ → Integrable (D c) μ → Integrable k μ →
    (∀ᵐ s ∂μ, 0 ≤ k s ∧
      (∀ p ∈ ball c R, HasFDerivAt (fun x => f x s) (D p s) p) ∧
      ∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖D p s - D q s‖ ≤ k s * ‖p - q‖) →
    let M₀ := fun s => ‖f c s‖ + R * ‖D c s‖ + R ^ 2 / 2 * k s
    let M₁ := fun s => ‖D c s‖ + R * k s
    let Φ := fun p => ∫ s, f p s ∂μ
    let L := fun p => ∫ s, D p s ∂μ
    let K := ∫ s, k s ∂μ
    let ΦA := fun (A : Set S) p => ∫ s in A, f p s ∂μ
    let LA := fun (A : Set S) p => ∫ s in A, D p s ∂μ
    let E₀ := fun A => ⨆ p : ball c R, ‖Φ p - ΦA A p‖
    let E₁ := fun A => ⨆ p : ball c R, ‖L p - LA A p‖
    Integrable M₀ μ ∧ Integrable M₁ μ ∧
    (∀ᵐ s ∂μ, ∀ p ∈ ball c R, ‖f p s‖ ≤ M₀ s ∧ ‖D p s‖ ≤ M₁ s) ∧
    (∀ p ∈ ball c R, Integrable (f p) μ ∧ Integrable (D p) μ) ∧
    ContDiffOn ℝ 1 Φ (ball c R) ∧
    (∀ p ∈ ball c R, HasFDerivAt Φ (L p) p) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖L p - L q‖ ≤ K * ‖p - q‖) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R,
      ‖Φ q - Φ p - L p (q - p)‖ ≤ K / 2 * ‖q - p‖ ^ 2) ∧
    (∀ A : Set S, MeasurableSet A →
      ContDiffOn ℝ 1 (ΦA A) (ball c R) ∧
      (∀ p ∈ ball c R, HasFDerivAt (ΦA A) (LA A p) p) ∧
      E₀ A ≤ ∫ s in Aᶜ, M₀ s ∂μ) ∧
    (∀ A : Set S, MeasurableSet A → E₁ A ≤ ∫ s in Aᶜ, M₁ s ∂μ) ∧
    (∀ A : ℕ → Set S, (∀ j, MeasurableSet (A j)) → Monotone A →
      μ (⋃ j, A j)ᶜ = 0 →
      Tendsto (fun j => E₀ (A j)) atTop (𝓝 0) ∧
      Tendsto (fun j => E₁ (A j)) atTop (𝓝 0))

end Specs.FourVolumeAnalysis.AN02
