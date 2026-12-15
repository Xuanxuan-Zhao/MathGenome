import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.BallReach
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

open Set Metric

namespace Geo05

universe u

/-- In a locally compact length space, a compact closed ball of nonnegative radius
is contained in a compact closed ball with the same center and a larger radius. -/
theorem exists_isCompact_closedBall_add {X : Type u} [MetricSpace X] [LocallyCompactSpace X]
    (hX : LengthSpace X) (o : X) {R : ℝ} (hR : 0 ≤ R)
    (hcompact : IsCompact (closedBall o R)) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (closedBall o (R + δ)) := by
  classical
  have hlocal (p : closedBall o R) :
      ∃ ρ : ℝ, 0 < ρ ∧ IsCompact (closedBall (p : X) (3 * ρ)) := by
    obtain ⟨r, hr, hc⟩ := Metric.exists_isCompact_closedBall (p : X)
    refine ⟨r / 3, div_pos hr (by norm_num), ?_⟩
    rwa [show 3 * (r / 3) = r by ring]
  choose ρ hρ hcompactρ using hlocal
  obtain ⟨cover, hcover⟩ := hcompact.elim_finite_subcover
    (fun p : closedBall o R => ball (p : X) (ρ p)) (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ ⟨x, hx⟩)⟩)
  have hne : cover.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hcover (mem_closedBall_self hR))
    exact ⟨p, hp⟩
  let δ := cover.inf' hne ρ / 2
  have hδ : 0 < δ :=
    div_pos ((Finset.lt_inf'_iff hne).mpr (fun p _ => hρ p)) (by norm_num)
  refine ⟨δ, hδ, (cover.isCompact_biUnion (fun p _ => hcompactρ p)).of_isClosed_subset
    isClosed_closedBall ?_⟩
  intro x hx
  obtain ⟨z, hz, hzx⟩ := exists_dist_le_of_lengthSpace hX hR
    (le_add_of_nonneg_right hδ.le) (mem_closedBall'.mp hx) hδ
  have hzmem : z ∈ closedBall o R := mem_closedBall'.mpr hz
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hcover hzmem)
  have hmin : cover.inf' hne ρ ≤ ρ p := Finset.inf'_le ρ hp
  have hδρ : δ < ρ p := by
    dsimp [δ]
    linarith only [hmin, hρ p]
  have hzp' := mem_ball.mp hzp
  have htriangle := dist_triangle_left x (p : X) z
  refine mem_iUnion₂.mpr ⟨p, hp, mem_closedBall.mpr ?_⟩
  linarith only [hδρ, hzx, hzp', htriangle]

end Geo05
