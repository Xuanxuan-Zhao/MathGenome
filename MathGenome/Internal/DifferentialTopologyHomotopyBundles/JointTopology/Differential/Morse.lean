import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Lattice.Nat
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Morse

/-! Public definitions for scalar Morse theory. -/
namespace JointTopology.Morse
open SmoothManifolds SmoothManifolds.ModelData
noncomputable section

abbrev squareSum : MorseData.Contracts.squareSumType :=
  @MorseData.squareSum

abbrev disk : MorseData.Contracts.diskType :=
  @MorseData.disk

abbrev sphereBoundary : MorseData.Contracts.sphereBoundaryType :=
  @MorseData.sphereBoundary

abbrev quadraticModel : MorseData.Contracts.quadraticModelType :=
  @MorseData.quadraticModel

abbrev IsSmoothReal : MorseData.Contracts.IsSmoothRealType :=
  @MorseData.IsSmoothReal

abbrev IsChartExtension : MorseData.Contracts.IsChartExtensionType :=
  @MorseData.IsChartExtension

abbrev IsCriticalChart : MorseData.Contracts.IsCriticalChartType :=
  @MorseData.IsCriticalChart

abbrev IsCritical : MorseData.Contracts.IsCriticalType :=
  @MorseData.IsCritical

abbrev chartHessian : MorseData.Contracts.chartHessianType :=
  @MorseData.chartHessian

abbrev HasHessianIn : MorseData.Contracts.HasHessianInType :=
  @MorseData.HasHessianIn

abbrev IsNonsingular : MorseData.Contracts.IsNonsingularType :=
  @MorseData.IsNonsingular

abbrev negativeIndex : MorseData.Contracts.negativeIndexType :=
  @MorseData.negativeIndex

abbrev HasIndex : MorseData.Contracts.HasIndexType :=
  @MorseData.HasIndex

abbrev IsNondegenerateCritical : MorseData.Contracts.IsNondegenerateCriticalType :=
  @MorseData.IsNondegenerateCritical

abbrev IsMorse : MorseData.Contracts.IsMorseType :=
  @MorseData.IsMorse

abbrev sublevel : MorseData.Contracts.sublevelType :=
  @MorseData.sublevel

abbrev level : MorseData.Contracts.levelType :=
  @MorseData.level

abbrev slab : MorseData.Contracts.slabType :=
  @MorseData.slab

abbrev IsRegularLevel : MorseData.Contracts.IsRegularLevelType :=
  @MorseData.IsRegularLevel

theorem negativeIndex_isGreatest {n : ℕ} (H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ) :
    IsGreatest {d : ℕ | ∃ V : Submodule ℝ (Euclidean n), Module.finrank ℝ V = d ∧
      ∀ v ∈ V, v ≠ 0 → H v v < 0} (negativeIndex H) := by
  let D := {d : ℕ | ∃ V : Submodule ℝ (Euclidean n), Module.finrank ℝ V = d ∧
    ∀ v ∈ V, v ≠ 0 → H v v < 0}
  have hne : D.Nonempty := by
    refine ⟨_, ⊥, rfl, ?_⟩
    intro v hv hn
    exact (hn hv).elim
  have hb : BddAbove D := by
    refine ⟨Module.finrank ℝ (Euclidean n), ?_⟩
    rintro d ⟨V, rfl, _⟩
    exact V.finrank_le
  exact ⟨Nat.sSup_mem hne hb, fun _ hd => le_csSup hb hd⟩

@[simp] theorem squareSum_zero_dim (x : Euclidean 0) : squareSum x = 0 := by
  simp [squareSum, MorseData.squareSum]

@[simp] theorem disk_zero : disk 0 = Set.univ := by
  ext x
  change squareSum x ≤ 1 ↔ x ∈ Set.univ
  simp

@[simp] theorem sphereBoundary_zero : sphereBoundary 0 = ∅ := by
  ext x
  change squareSum x = 1 ↔ x ∈ (∅ : Set (Euclidean 0))
  simp

theorem regular_of_empty {n : ℕ} {a : ModelKind} {M : Type*} [TopologicalSpace M]
    (S : Manifold n a M) (f : M → ℝ) (t : ℝ) (h : level f t = ∅) :
    IsRegularLevel S f t := by
  intro p hp
  exact False.elim (Set.notMem_empty p (h ▸ (show p ∈ level f t from hp)))

end
end JointTopology.Morse
