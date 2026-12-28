import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.Topology

open Set
namespace Specs.FourVolumeAnalysis.AN17

universe u v

def boundaryGap_pos : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] {U : Set X}
    {T : Icc (0 : ℝ) 1 × ↥(closure U) → X},
    CompactHomotopy U T →
    (∀ (t : Icc (0 : ℝ) 1) (x : ↥(frontier U)),
      x.val ≠ T (t, ⟨x.val, frontier_subset_closure x.property⟩)) →
    0 < boundaryGap U T

def compactMap_approximation : Prop :=
  ∀ {D : Type u} [TopologicalSpace D] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : D → X}, CompactMap T → ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset X) (E : Submodule ℝ X) (P : D → X),
      (↑s : Set X) ⊆ closure (range T) ∧ FiniteDimensional ℝ E ∧
      IsCompact (convexHull ℝ (↑s : Set X)) ∧ convexHull ℝ (↑s : Set X) ⊆ E ∧
      Continuous P ∧ range P ⊆ convexHull ℝ (↑s : Set X) ∧
      ∀ x, ‖P x - T x‖ ≤ ε / 2

def sliceCompact_not_joint : Prop :=
  let H := lp (fun _ : ℕ => ℝ) 2
  let B := Metric.closedBall (0 : H) 1
  ∃ T : Icc (0 : ℝ) 1 × ↥B → H, Continuous T ∧
    (∀ t, CompactMap (fun x => T (t, x))) ∧
    (∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈ range T) ∧
    ¬ IsCompact (closure (range T))

end Specs.FourVolumeAnalysis.AN17
