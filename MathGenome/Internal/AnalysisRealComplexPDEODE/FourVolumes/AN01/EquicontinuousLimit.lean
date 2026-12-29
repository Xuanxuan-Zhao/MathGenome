import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.UniformLimits
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.EquicontinuousLimit
import Mathlib.Tactic.Linarith

open Filter SingleVariableAnalysis
open scoped Topology

namespace FourVolumes.AN01

theorem uniform_limit_of_equicontinuous_dense :
  ∀ {a b : ℝ}, a < b → ∀ (g : ℕ → Set.Icc a b → ℝ) (E : Set (Set.Icc a b)),
    Dense E →
    (∀ x ∈ E, ∃ l : ℝ, Tendsto (fun n => g n x) atTop (𝓝 l)) →
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x y : Set.Icc a b),
      |x.val - y.val| < δ → |g n x - g n y| < ε) →
    ∃ f : Set.Icc a b → ℝ, RealUniformConverges g f := by
  intro a b _ g E hE hp he
  apply (uniform_cauchy_iff g).2
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδ, hmod⟩ := he _ hthird
  let U : E → Set (Set.Icc a b) := fun y => Metric.ball y.val δ
  have cover : Set.univ ⊆ ⋃ y : E, U y := by
    intro x _
    obtain ⟨y, hy, hyE⟩ := Metric.dense_iff.mp hE x δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨y, hyE⟩, Metric.mem_ball.mpr
      (by rw [dist_comm]; exact Metric.mem_ball.mp hy)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) cover
  have tail (y : E) : ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      dist (g n y.val) (g m y.val) < ε / 3 := by
    obtain ⟨l, hl⟩ := hp y.val y.property
    exact Metric.cauchySeq_iff.mp hl.cauchySeq _ hthird
  choose N hN using tail
  refine ⟨s.sup N, ?_⟩
  intro m hm n hn x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have near : |x.val - y.val.val| < δ := by
    rw [← Real.dist_eq]
    exact Metric.mem_ball.mp hxy
  have hbound : N y ≤ s.sup N := Finset.le_sup hy
  have middle := hN y n (hbound.trans hn) m (hbound.trans hm)
  rw [← Real.dist_eq]
  apply lt_of_le_of_lt (dist_triangle4 _ (g n y.val) (g m y.val) _)
  rw [dist_comm (g m y.val) (g m x), Real.dist_eq (g n x), Real.dist_eq (g m x)]
  linarith [hmod n x y.val near, hmod m x y.val near]

end FourVolumes.AN01
