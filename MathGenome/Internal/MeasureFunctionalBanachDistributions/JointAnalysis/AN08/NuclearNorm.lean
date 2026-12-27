import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NuclearMap
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearNorm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section
namespace JointAnalysis.AN08
open AN07 Filter Topology

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- AN08-D03-03. Infimum of the costs of all nuclear representations. -/
def nuclearNorm (T : {T : X →L[𝕜] Y // IsNuclearMap T}) : ℝ :=
  sInf {c : ℝ | ∃ φ y, IsNuclearRepresentation T.val φ y ∧ c = nuclearCost φ y}

/-- Nuclearity gives a nonempty cost set, and all costs are nonnegative. -/
theorem isGLB_nuclearNorm (T : {T : X →L[𝕜] Y // IsNuclearMap T}) :
    IsGLB {c : ℝ | ∃ φ y, IsNuclearRepresentation T.val φ y ∧ c = nuclearCost φ y}
      (nuclearNorm T) := by
  apply isGLB_csInf
  · obtain ⟨φ, y, h⟩ := T.property
    exact ⟨_, φ, y, h, rfl⟩
  · refine ⟨0, ?_⟩
    rintro c ⟨φ, y, _, rfl⟩
    exact tsum_nonneg fun j => mul_nonneg (norm_nonneg (φ j)) (norm_nonneg (y j))

/-- A finite cost series converges absolutely at each input, so ordered
partial sums detect the same value as the unordered sum. -/
theorem nuclearSeries (φ : ℕ → X →L[𝕜] 𝕜) (y : ℕ → Y)
    (h : Summable (fun j => ‖φ j‖ * ‖y j‖)) (x : X) (z : Y) :
    Summable (fun j => ‖φ j x • y j‖) ∧
    (HasSum (fun j => φ j x • y j) z ↔
      Tendsto (fun n => ∑ j ∈ Finset.range n, φ j x • y j) atTop (𝓝 z)) := by
  have ha : Summable (fun j => ‖φ j x • y j‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (h.mul_right ‖x‖)
    rw [norm_smul, mul_right_comm ‖φ j‖]
    exact mul_le_mul_of_nonneg_right ((φ j).le_opNorm x) (norm_nonneg _)
  refine ⟨ha, HasSum.tendsto_sum_nat, fun hz => ?_⟩
  have hs := ha.of_norm.hasSum
  exact (tendsto_nhds_unique hs.tendsto_sum_nat hz) ▸ hs

end JointAnalysis.AN08
