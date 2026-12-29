import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

open Set Filter FourVolumes.EQ02
open scoped Topology
namespace Specs.FourVolumes.EQ02

/-- Uniform convergence in the path metric, with arbitrary starting path.
Uniqueness compares total representatives only on the solution interval. -/
def picardLindelof_box : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a : ℝ} {ξ : E} {b M L h : ℝ}
    (hf : BoxBound f s a ξ b M), BoxLipschitz f s a ξ b L →
    ∀ (hh : 0 < h), h ≤ a → M * h ≤ b → L * h < 1 →
    let J := Icc (s - h) (s + h)
    let t₀ : J := ⟨s, sub_le_self _ hh.le, le_add_of_nonneg_right hh.le⟩
    let x₀ : ↥(Metric.closedBall ξ b) := ⟨ξ, Metric.mem_closedBall_self hf.2.1.le⟩
    ∃ H : PicardPreserves f t₀ x₀, ∃ p : BallPath J ξ b,
      ClassicalIVP (ClosedBox s a ξ b) f J (ballPathFun p) s ξ ∧
      (∀ y, ClassicalIVP (ClosedBox s a ξ b) f J y s ξ → EqOn y (ballPathFun p) J) ∧
      ∀ z : BallPath J ξ b, Tendsto (picardIterate f t₀ x₀ H z) atTop (𝓝 p) ∧
        ∀ j : ℕ, ballPathDist (picardIterate f t₀ x₀ H z j) p ≤
          (L * h) ^ j * ballPathDist (picardMap f t₀ x₀ H z) z / (1 - L * h)

def picardLindelof_overlap : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    IsOpen U → LocalStateLipschitzOnTime univ U f →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

end Specs.FourVolumes.EQ02
