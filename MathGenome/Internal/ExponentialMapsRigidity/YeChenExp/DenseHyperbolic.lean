import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DenseHyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LContradiction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ParameterDisk

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LContradiction
open Metric Set

namespace YeChenExp

/-- The standing-hypothesis contradiction yields density in the parameter space. -/
theorem dense_hyperbolic_conditional
    (hStanding : Specs.YeChenExp.LContradiction.no_standing_type) :
    Specs.YeChenExp.DenseHyperbolic.dense_hyperbolic_type := by
  change Dense {c : Specs.YeChenExp.Exp.Parameter | Specs.YeChenExp.Exp.Hyperbolic c}
  refine dense_iff_inter_open.mpr ?_
  intro U hU hNonempty
  by_contra hDisjoint
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU a ha
  have hDist : 0 < dist (0 : ℂ) (a : ℂ) := dist_pos.mpr a.property.symm
  let r := min ε (dist (0 : ℂ) (a : ℂ)) / 2
  have hMin : 0 < min ε (dist (0 : ℂ) (a : ℂ)) := lt_min hε hDist
  have hr : 0 < r := half_pos hMin
  have hlt := half_lt_self hMin
  have hrε : r < ε := hlt.trans_le (min_le_left _ _)
  have hrDist : r < dist (0 : ℂ) (a : ℂ) := hlt.trans_le (min_le_right _ _)
  have hClosed : closedBall (a : ℂ) r ⊆ ({0} : Set ℂ)ᶜ := by
    intro z hz hzZero
    have hzEq : z = 0 := mem_singleton_iff.mp hzZero
    subst z
    exact (not_le_of_gt hrDist) (mem_closedBall.mp hz)
  have hNoHyperbolic : ∀ c : Parameter, (c : ℂ) ∈ ball (a : ℂ) r → ¬ Hyperbolic c := by
    intro c hc hHyp
    have hcε : c ∈ ball a ε := (mem_ball.mp hc).trans hrε
    exact hDisjoint ⟨c, hBall hcε, hHyp⟩
  obtain ⟨μ, hμ⟩ :=
    standing_on_relatively_compact_disk (a : ℂ) r hr hClosed hNoHyperbolic a
      (mem_ball_self hr)
  exact hStanding (a : ℂ) μ hμ

end YeChenExp

theorem _root_.«YeChenExp».«dense_hyperbolic» : _root_.«Specs».«YeChenExp».«DenseHyperbolic».«dense_hyperbolic_type» :=
  @_root_.«YeChenExp».«dense_hyperbolic_conditional» (@_root_.«YeChenExp».«no_standing»)
