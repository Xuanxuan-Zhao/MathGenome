import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphPeak
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EllipticHolder

noncomputable section
open Set Metric
open scoped ContDiff
open P201Specs.Elliptic P201Specs.Elliptic.VariableSchauder
namespace IndexGeometry.GEO12.GraphInterior
open GraphPeak

abbrev E := (Space →L[ℝ] Space →L[ℝ] ℝ) × (Space →L[ℝ] Space →L[ℝ] Space)
abbrev D := Plane →L[ℝ] ℝ

def interiorType : Prop :=
  ∀ (ρ δ B : ℝ), 0 < ρ → 0 < δ → δ ≤ ρ / 2 → 0 ≤ B →
  ∀ (C : ℕ → ℝ) (K U : Set (E × D)), IsCompact K → IsOpen U → K ⊆ U →
  ∀ (a : Fin 2 → Fin 2 → E × D → ℝ) (F : E × D → ℝ)
    (Q : (E × D) × (Plane →L[ℝ] D) → ℝ),
    (∀ i j, ContDiffOn ℝ ∞ (a i j) U) → ContDiffOn ℝ ∞ F U →
    ContinuousOn Q (U ×ˢ univ) →
    ∃ (r : ℝ) (C' : ℕ → ℝ), 0 < r ∧ r ≤ δ ∧
    ∀ (W : Space → E) (u : Plane → ℝ),
      ContDiffOn ℝ ∞ W (ball 0 ρ) →
      (∀ k : ℕ, ∀ x ∈ ball 0 ρ, ‖iteratedFDeriv ℝ k W x‖ ≤ C k) →
      ContDiffOn ℝ ∞ u (ball 0 δ) → u 0 = 0 →
      (∀ z ∈ ball 0 δ, ‖fderiv ℝ u z‖ ≤ 1/10) →
      (∀ z ∈ ball 0 δ, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ B) →
      (∀ z ∈ ball 0 δ, (z, u z) ∈ ball (0 : Space) δ) →
      let J := fun z => (W (z, u z), fderiv ℝ u z)
      let A := fun z => Matrix.of fun i j => a i j (J z)
      (∀ z ∈ ball 0 δ, J z ∈ K) →
      UniformlyEllipticOn (1/4) A (ball 0 δ) →
      (∀ z ∈ ball 0 δ, nondivergenceOperator A 0 0 u z = F (J z)) →
      ∀ z ∈ ball 0 r, (∀ k : ℕ, ‖iteratedFDeriv ℝ k u z‖ ≤ C' k) ∧
        |Q (J z, fderiv ℝ (fderiv ℝ u) z) - Q (J 0, fderiv ℝ (fderiv ℝ u) 0)| ≤ 1/4

end IndexGeometry.GEO12.GraphInterior
