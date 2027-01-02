import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PolyMetric

noncomputable section
open Set Metric Topology
namespace IndexGeometry.TOP08.Coverage
open Structures

/-- B selects the coordinates constrained to be nonnegative. Use ∅ for a
full cube and a singleton for a boundary chart. -/
def cube {n : ℕ} (B : Set (Fin n)) (r : ℝ) : Set (Fin n → ℝ) :=
  closedBall 0 r ∩ {x | ∀ i ∈ B, 0 ≤ x i}

/-- A finite sequence of increments with a common total budget for
the uniform and Lipschitz errors in the recorded coordinates. -/
def Budget {E F : Type} [MetricSpace E] [NormedAddCommGroup F]
    (D : Set E) (u : E → F) (δ : ℝ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → E → F) (b : Fin m → ℝ),
    (∑ i, b i) ≤ δ ∧ (∀ x ∈ D, u x = ∑ i, v i x) ∧
    ∀ i, (∀ x ∈ D, ‖v i x‖ ≤ b i) ∧
      ∀ x ∈ D, ∀ y ∈ D, dist (v i x) (v i y) ≤ b i * dist x y

end IndexGeometry.TOP08.Coverage

namespace Specs.IndexGeometry.TOP08.Coverage
open _root_.IndexGeometry.TOP08.Coverage _root_.IndexGeometry.TOP08.Structures
open _root_.IndexGeometry.TOP08.PolyMetric _root_.IndexGeometry.TOP08.Refinement

def cubes : Prop :=
  ∀ (n : ℕ) (B : Set (Fin n)) (u : (Fin n → ℝ) → Fin n → ℝ),
    Budget (cube B 2) u (1/2) →
    (∀ x ∈ cube B 2, ∀ i ∈ B, x i = 0 → u x i = 0) →
    cube B 1 ⊆ (fun x => x + u x) '' cube B 2

/-- The compact part lies in ordinary charts (in the paper, on the double).
Only finitely many compact source sets in these charts need control. -/
def compact : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (A : Set (Patch X F)), ChartFamily A →
  ∀ (K : Mesh E) (f : E → X), Admissible A K f →
  ∀ S : Set X, IsCompact S → S ⊆ interior (f '' space K) →
    (∀ y ∈ S, ∃ a ∈ A, y ∈ a.dom ∧ a.coord '' a.dom ∈ 𝓝 (a.coord y)) →
    ∃ (W : Set (Patch X F × Set E)) (δ : ℝ), W.Finite ∧ 0 < δ ∧
      (∀ w ∈ W, w.1 ∈ A ∧ IsCompact w.2 ∧ w.2 ⊆ space K ∩ f ⁻¹' w.1.dom) ∧
      ∀ h : E → X, (∀ w ∈ W, MapsTo h w.2 w.1.dom ∧
        Budget w.2 (fun x => w.1.coord (h x) - w.1.coord (f x)) δ) →
        S ⊆ h '' space K
end Specs.IndexGeometry.TOP08.Coverage
