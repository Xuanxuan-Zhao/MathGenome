import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.SchmidtModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.BoundedTopologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Monotone

noncomputable section
namespace IndexGeometry.AN10.DiagonalIdeal
open SchmidtModel Filter
open scoped ENNReal InnerProductSpace
universe u v w
variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (b : HilbertBasis I ℂ K) (d : I → ℝ)

/-- Restricted to the positive cone in the weight laws. -/
def weight (A : K →L[ℂ] K) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (d j * (⟪b j, A (b j)⟫_ℂ).re)

/-- Maximal diagonal graph. Existence of the output vector means precisely
that the scaled coordinates belong to ℓ², via the onto isometry b.repr. -/
def diagonalGraph (x y : K) : Prop :=
  ∀ j, b.repr y j = (d j : ℂ) * b.repr x j

namespace Spec
def laws : Prop :=
  ∀ (I : Type u) (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [Countable I]
    (b : HilbertBasis I ℂ K) (d : I → ℝ), (∀ j, 0 < d j) →
  weight b d 0 = 0 ∧
  (∀ A B, 0 ≤ A → 0 ≤ B → weight b d (A+B) = weight b d A + weight b d B) ∧
  (∀ (r : ℝ) A, 0 ≤ r → 0 ≤ A → weight b d ((r : ℂ) • A) = ENNReal.ofReal r * weight b d A) ∧
  (∀ A, 0 ≤ A → weight b d A = 0 → A = 0) ∧
  (∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (A : ι → K →L[ℂ] K), (∀ i, 0 ≤ A i) → Monotone A →
    (∃ C : ℝ, ∀ i, ‖A i‖ ≤ C) →
    ∃ L, IsLUB (Set.range A) L ∧ weight b d L = ⨆ i, weight b d (A i)) ∧
  ∀ A : K →L[ℂ] K, 0 ≤ A →
    A ∈ @closure _ (C05.Spec.ultraweak K) {B | 0 ≤ B ∧ weight b d B < ∞}

def realization : Prop :=
  ∀ (I : Type u) (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [Countable I]
    (b : HilbertBasis I ℂ K) (d : I → ℝ), (∀ j, 0 < d j) →
  ∃ N : Submodule ℂ (K →L[ℂ] K), ∃ Λ : N →ₗ[ℂ] HS I K,
    (∀ A, A ∈ N ↔ weight b d (star A * A) < ∞) ∧
    Function.Injective Λ ∧ DenseRange Λ ∧
    (∀ A : N, weight b d (star A.val * A.val) = ENNReal.ofReal (‖Λ A‖ ^ 2)) ∧
    (∀ (A : N) j, Λ A j = (Real.sqrt (d j) : ℂ) • A.val (b j)) ∧
    (∀ (A : N) x y, diagonalGraph b (fun j => Real.sqrt (d j)) x y →
      op b (Λ A) x = A.val y) ∧
    ∀ (T : K →L[ℂ] K) (A : N), ∃ h : T * A.val ∈ N,
      op b (Λ ⟨T * A.val,h⟩) = T.comp (op b (Λ A))
end Spec
end IndexGeometry.AN10.DiagonalIdeal
