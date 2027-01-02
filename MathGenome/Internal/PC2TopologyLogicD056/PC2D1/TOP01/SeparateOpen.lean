import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Sep
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.SeparateOpen
import Mathlib.Tactic.Linarith

namespace PC2D1.TOP01

/-- A uniform perturbation by less than one third of the minimum image
distance preserves separation of all pairs at distance at least `e`. -/
theorem isOpen_sep (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (e : ℝ) (he : 0 < e) : IsOpen (Sep X n e he) := by
  rw [Metric.isOpen_iff]
  intro g hg
  let K : Set (X × X) := {p | e ≤ dist p.1 p.2}
  by_cases hK : K.Nonempty
  · have hc : IsCompact K :=
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
    let D : X × X → ℝ := fun p => dist (g p.1) (g p.2)
    have hD : Continuous D :=
      (g.continuous.comp continuous_fst).dist (g.continuous.comp continuous_snd)
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hK hD.continuousOn
    have hpos : 0 < D p := dist_pos.mpr (mem_sep_iff.mp hg p.1 p.2 hp)
    refine ⟨D p / 3, by linarith, ?_⟩
    intro f hf
    have hfg : dist g f < D p / 3 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hf
    apply mem_sep_iff.mpr
    intro x y hxy hEq
    have hlow : D p ≤ dist (g x) (g y) := isMinOn_iff.mp hmin (x, y) hxy
    have htri := dist_triangle_right (g x) (g y) (f x)
    have hx := ContinuousMap.dist_apply_le_dist (f := g) (g := f) x
    have hy := ContinuousMap.dist_apply_le_dist (f := g) (g := f) y
    rw [← hEq] at hy
    linarith only [hpos, hlow, hfg, htri, hx, hy]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro f _
    exact mem_sep_iff.mpr fun x y hxy => (hK ⟨(x, y), hxy⟩).elim

end PC2D1.TOP01
