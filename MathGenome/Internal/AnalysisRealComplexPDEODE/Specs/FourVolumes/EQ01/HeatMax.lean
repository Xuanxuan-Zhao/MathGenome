import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

open Set
namespace FourVolumes.EQ01.HeatMax.Spec
open FourVolumes.EQ01.Spatial.Spec

/-- The bound on the initial and lateral faces propagates through the closed
cylinder. Only existence of the indicated interior derivatives is needed. -/
def maximumPrinciple : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (T κ M : ℝ) (u : ℝ → Space n → ℝ),
    Bornology.IsBounded (Ω : Set (Space n)) →
    0 < κ →
    ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure (Ω : Set (Space n))) →
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s => u s x) t ∧
      DifferentiableAt ℝ (u t) x ∧
      (∀ i : Fin n, DifferentiableAt ℝ (multiPartial (u t) {i}) x) ∧
      deriv (fun s => u s x) t ≤ κ * laplacian (u t) x) →
    (∀ x ∈ closure (Ω : Set (Space n)), u 0 x ≤ M) →
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier (Ω : Set (Space n)), u t x ≤ M) →
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure (Ω : Set (Space n)), u t x ≤ M

end FourVolumes.EQ01.HeatMax.Spec
