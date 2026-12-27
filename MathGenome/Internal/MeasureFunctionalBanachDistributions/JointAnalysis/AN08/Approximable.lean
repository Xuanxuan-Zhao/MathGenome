import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Approximable

namespace JointAnalysis.AN08

variable (𝕜 X Y : Type*) [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The finite-rank bounded operators of AN08-C06-03. -/
def finiteRank : Submodule 𝕜 (X →L[𝕜] Y) := Specs.finiteRank 𝕜 X Y

/-- The operator-norm closure 𝒜(X,Y) of the finite-rank operators. -/
def approximable : Submodule 𝕜 (X →L[𝕜] Y) := (finiteRank 𝕜 X Y).topologicalClosure

theorem isClosed_approximable : IsClosed (approximable 𝕜 X Y : Set (X →L[𝕜] Y)) :=
  (finiteRank 𝕜 X Y).isClosed_topologicalClosure

theorem finiteRank_le_approximable : finiteRank 𝕜 X Y ≤ approximable 𝕜 X Y :=
  (finiteRank 𝕜 X Y).le_topologicalClosure

variable {𝕜 X Y}

theorem mem_finiteRank_iff (T : X →L[𝕜] Y) :
    T ∈ finiteRank 𝕜 X Y ↔ FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
  Iff.rfl

theorem mem_approximable_iff (T : X →L[𝕜] Y) :
    T ∈ approximable 𝕜 X Y ↔
      ∀ ε : ℝ, 0 < ε → ∃ F ∈ finiteRank 𝕜 X Y, ‖T - F‖ < ε := by
  change T ∈ closure (finiteRank 𝕜 X Y : Set (X →L[𝕜] Y)) ↔ _
  simp only [Metric.mem_closure_iff, dist_eq_norm, SetLike.mem_coe]

end JointAnalysis.AN08
