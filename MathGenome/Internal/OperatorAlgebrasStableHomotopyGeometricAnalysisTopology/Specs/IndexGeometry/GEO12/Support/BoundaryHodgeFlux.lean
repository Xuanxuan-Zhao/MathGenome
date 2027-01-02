import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.InteriorLp

noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal
namespace IndexGeometry.GEO12.BoundaryHodge.Flux

abbrev VectorField := D → X → ℝ
abbrev Tensor := D → D → X → ℝ
abbrev Coeff := X → Matrix D D ℝ

def innerBall (r : ℝ) : Domain 4 := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

def Curl (U : Domain 4) (u : VectorField) (F : Tensor) : Prop :=
  ∀ i j (φ : Test ℝ U),
    (∫ x, F i j x * φ x ∂domainMeasure U) =
      (∫ x, u i x * partialAt φ j x ∂domainMeasure U) -
      (∫ x, u j x * partialAt φ i x ∂domainMeasure U)

def flux (A : Coeff) (u : VectorField) : VectorField :=
  fun i x => ∑ j, A x i j * u j x

/-- On the half-ball the test space still uses the full ball. -/
def Div (U : Domain 4) (A : Coeff) (u : VectorField) (h : X → ℝ) : Prop :=
  ∀ φ : Test ℝ ball, (∫ x, h x * φ x ∂domainMeasure U) =
    ∑ i, ∫ x, flux A u i x * partialAt φ i x ∂domainMeasure U

def Admissible (A : Coeff) (η L : ℝ) : Prop :=
  (∀ x ∈ (ball : Set X), (A x).IsSymm) ∧
  (∀ i j : D, ∀ x ∈ (ball : Set X), ∀ y ∈ (ball : Set X),
    ‖A x i j - A y i j‖ ≤ L * dist x y) ∧
  ∀ i j : D, ∀ x ∈ (ball : Set X), ‖A x i j - (1 : Matrix D D ℝ) i j‖ ≤ η

def size (p : ℝ≥0∞) (u : VectorField) (F : Tensor) (h : X → ℝ) :=
  (∑ i, lpNorm (u i) p μ) + (∑ i, ∑ j, lpNorm (F i j) p μ) + lpNorm h p μ

end IndexGeometry.GEO12.BoundaryHodge.Flux

namespace Specs.IndexGeometry.GEO12.BoundaryHodge.Flux
open _root_.IndexGeometry.GEO12.BoundaryHodge
open _root_.IndexGeometry.GEO12.BoundaryHodge.Flux

def interior : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
  ∃ η : ℝ, 0 < η ∧ ∀ L r : ℝ, 0 ≤ L → 0 < r → r < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ (A : Coeff) (u : VectorField) (F : Tensor) (h : X → ℝ),
    Admissible A η L → (∀ i, MemLp (u i) p μ) → (∀ i j, MemLp (F i j) p μ) →
    MemLp h p μ → Curl ball u F → Div ball A u h →
    ∃ w : D → W ℝ (innerBall r) 1 p,
      (∀ i, (P102.U4.sobolevUnderlying (w i) : X → ℝ) =ᵐ[domainMeasure (innerBall r)] u i) ∧
      (∑ i, ‖w i‖) ≤ C * size p u F h

end Specs.IndexGeometry.GEO12.BoundaryHodge.Flux
