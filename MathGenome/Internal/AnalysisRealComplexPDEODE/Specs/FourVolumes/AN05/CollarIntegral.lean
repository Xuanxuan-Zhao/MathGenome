import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_PRODUCTS

noncomputable section
open TopologicalSpace Filter MeasureTheory
open scoped ContDiff Topology
namespace FourVolumes.AN05

/-- K is the compact interior region outside which the potentials agree in B. -/
def CollarPair {n : ℕ} (Ω : Opens (Cn n)) (B K : Set (Cn n))
    (h u v : Cn n → ℝ) : Prop :=
  BoundedPSH Ω u ∧ BoundedPSH Ω v ∧ Set.EqOn u h (B \ K) ∧
  Set.EqOn v h (B \ K) ∧ (∀ z ∈ B, u z ≤ v z) ∧
  ∃ g : ℕ → Cn n → ℝ, (∀ k, BoundedPSH Ω (g k) ∧ ContDiffOn ℝ ∞ (g k) Ω ∧
    Set.EqOn (g k) h (B \ K)) ∧
    ∀ z ∈ B, Antitone (fun k => g k z) ∧ Tendsto (fun k => g k z) atTop (𝓝 (v z))

/-- The open set can in particular be any Euclidean ball relatively compact in Ω.
The common collar values need no specified extension outside B. -/
def Expected.collarIntegral : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ B K : Set (Cn n), IsOpen B → IsCompact (closure B) → closure B ⊆ Ω →
    IsCompact K → K ⊆ B → ∀ h u v, CollarPair Ω B K h u v →
    ∀ us vs, List.Forall₂ (CollarPair Ω B K h) us vs → p + us.length ≤ n →
    ∀ S Q, RecursiveProduct T us S → RecursiveProduct T vs Q →
    ∀ μ ν, IsTraceMeasure (p + us.length) S μ → IsTraceMeasure (p + vs.length) Q ν →
    (∫ z in B, u z ∂μ) ≤ ∫ z in B, v z ∂ν

end FourVolumes.AN05
