import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodgeFlux

noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.BoundaryHodge.Patches
open Flux

/-- True selects the upper half, false the full ball. -/
def patch (half : Bool) (r : ℝ) : Domain 4 :=
  if half then ⟨(innerBall r : Set X) ∩ {x | 0 < x 0},
    (innerBall r).isOpen.inter (isOpen_lt continuous_const (by fun_prop))⟩
  else innerBall r

def closedPatch (half : Bool) : Set X :=
  if half then Metric.closedBall 0 1 ∩ {x | 0 ≤ x 0} else Metric.closedBall 0 1

structure Regular (half : Bool) (k : ℕ) (η L : ℝ) (A : Coeff) : Prop where
  symm : ∀ x ∈ closedPatch half, (A x).IsSymm
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) (closedPatch half)
  jets : ∀ i j (m : ℕ), m ≤ k+1 → ∀ x ∈ closedPatch half,
    ‖iteratedFDerivWithin ℝ m (fun y => A y i j) (closedPatch half) x‖ ≤ L
  close : ∀ i j, ∀ x ∈ closedPatch half, ‖A x i j - (1 : Matrix D D ℝ) i j‖ ≤ η
  face : half = true → ∀ j : D, j ≠ 0 → ∀ x ∈ closedPatch half, x 0 = 0 → A x 0 j = 0

def Estimate (half : Bool) (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η L r C : ℝ) : Prop :=
  ∀ (A : Coeff) (u : VectorField) (F : D → D → W ℝ (patch half 1) k p)
    (h : W ℝ (patch half 1) k p),
    Regular half k η L A → (∀ i, MemLp (u i) p (domainMeasure (patch half 1))) →
    Curl (patch half 1) u (fun i j => P102.U4.sobolevUnderlying (F i j)) →
    Div (patch half 1) A u (P102.U4.sobolevUnderlying h) →
    ∃ w : D → W ℝ (patch half r) (k+1) p,
      (∀ i, (P102.U4.sobolevUnderlying (w i) : X → ℝ) =ᵐ[domainMeasure (patch half r)] u i) ∧
      (∑ i, ‖w i‖) ≤ C * ((∑ i, lpNorm (u i) p (domainMeasure (patch half 1))) +
        (∑ i, ∑ j, ‖F i j‖) + ‖h‖)

end IndexGeometry.GEO12.BoundaryHodge.Patches

namespace Specs.IndexGeometry.GEO12.BoundaryHodge.Patches
open _root_.IndexGeometry.GEO12.BoundaryHodge.Patches

def localEstimate : Prop :=
  ∀ (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p < ⊤ →
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ C : ℝ, 0 < C ∧ ∀ half : Bool, Estimate half k p η L (1/2) C

end Specs.IndexGeometry.GEO12.BoundaryHodge.Patches
